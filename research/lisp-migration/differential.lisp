(require :asdf)
(asdf:load-asd (merge-pathnames "lemora-search.asd" *load-truename*))
(asdf:load-system "lemora-search")
(in-package :lemora-search)
(defun join-comma (items) (format nil "~{~A~^,~}" items))
(defun path-text (path) (if path (format nil "~{~A~}" path) "-"))
(defun outcome (term path cap)
  (handler-case (encode-term (contract term path cap))
    (search-error (e) (ecase (search-error-code e)
                        (:leaf-limit "limit") (:not-redex "not-redex")))))
;; Explicit TAB formatting avoids Lisp reader syntax in the interchange format.
(defun emit (&rest fields)
  (loop for f in fields for first = t then nil do
    (unless first (write-char #\Tab)) (princ f))
  (terpri))
(loop for n from 1 to 8 do
  (dolist (term (enumerate-trees n))
    (loop for order in *orders* for o from 0
          for paths = (redexes term order) do
      (emit "R" (encode-term term) o (join-comma (mapcar #'path-text paths))
            (join-comma (mapcar (lambda (p) (outcome term p 32)) paths))
            (join-comma (mapcar (lambda (p) (outcome term p n)) paths))))
    (when (<= n 6)
      (dotimes (origin n)
        (let ((marked (mark-origin term origin)))
          (multiple-value-bind (verdict witness) (explore marked 12 20)
            (emit "M" (encode-term marked)
                  (ecase verdict
                    (:budget "budget")
                    (:unsafe (format nil "unsafe:~A" (encode-term witness)))
                    (:complete (format nil "complete:~A" (join-comma (mapcar #'encode-term witness)))))))))
      (dolist (target (loop for size from 1 to 6 append (enumerate-trees size)))
        (dolist (budget '(0 1 16))
          (emit "Q" (encode-term term) (encode-term target) budget
                (string-downcase (symbol-name (reachable term target budget)))))))))

(defun bool-text (x) (if x "true" "false"))
(loop for a in (list (make-automaton 0 '((1 0 1) (2 1 1) (1 0 0)) '(nil nil t))
                    (make-automaton 1 '((0 1) (1 0)) '(t nil))
                    (make-automaton 0 '((1 1) (1 1)) '(t nil))
                    (normalization-automaton))
      for i from 0 do
  (let ((bound (language-bound a)))
    (emit "A" i (realized a) (normal-form-states a) (certified-divergent-states a)
          (join-comma (coerce (s-step-pairs a) 'list)) (bool-text (s-forward-closed-p a))
          (if (eq bound :infinite) "infinite" bound)))
  (loop for n from 1 to 8 do
    (dolist (term (enumerate-trees n))
      (let ((q (automaton-eval a term)))
        (emit "E" i (encode-term term) q (bool-text (accepted-p a q))
              (split-states a term) (bool-text (split-event-p a term)))))))

(defun bits-text (mask n)
  (coerce (loop for q below n collect (if (logbitp q mask) #\1 #\0)) 'string))
(loop for a in (list (compositional-algebra 1 100) (minimal-compositional-algebra 100))
      for i from 0 for d = (symbolic-algebra-algebra a) for n = (automaton-n d) do
  (emit "S" i (automaton-leaf d) (aref (symbolic-algebra-holes a) 0)
        (bits-text (accepting-mask d) n) (bits-text (unsafe-states a) n)
        (bits-text (protection-kernel a) n))
  (dotimes (q n) (emit "T" i q (join-comma (loop for r below n collect (op d q r))))))
(apply #'emit "U" (audit-mark-union 1000))

(let ((models (coerce
                (loop for code below 16 append
                  (loop for leaf below 2 append
                    (loop for mask below 4 collect
                      (make-automaton leaf
                        (loop for i below 2 collect
                          (loop for j below 2 collect (ldb (byte 1 (+ (* 2 i) j)) code)))
                        (loop for i below 2 collect (logbitp i mask))))))
                'vector)))
  (loop for a across models for i from 0 do
    (let ((bound (language-bound a)))
      (emit "B" i (realized a) (join-comma (coerce (s-step-pairs a) 'list))
            (bool-text (s-forward-closed-p a)) (if (eq bound :infinite) "infinite" bound)))
    (dolist (j '(0 1 7 31 63 127))
      (emit "C" i j (bool-text (language-equivalent-p a (aref models j))))))
  (let ((a (minimal-compositional-algebra 100)))
    (loop for n from 1 to 5 do
      (dolist (term (enumerate-trees n))
        (dotimes (origin n)
          (let ((m (mark-origin term origin)))
            (emit "P" (encode-term m)
                  (join-comma (mapcar #'path-text (uncertified-mark-addresses m a)))))))))
  (let ((invariant (make-automaton 0 '((0)) '(t))))
    (dolist (j '(0 1 7 31 63 127))
      (loop for n from 1 to 5 do
        (dolist (term (enumerate-trees n))
          (emit "I" j (encode-term term)
                (let ((verdict (invariant-slice-event term invariant (aref models j) 8)))
                  (if verdict (string-downcase (symbol-name verdict)) "unknown"))))))))

(defun templates (n)
  (if (= n 1) (list :s (hole 0))
      (loop for i from 1 below n append
        (loop for l in (templates i) append
          (loop for r in (templates (- n i)) collect (app l r))))))
(defun result-text (verdict witness)
  (let ((tag (string-downcase (symbol-name verdict))))
    (case verdict
      ((:unsafe :safe-normal) (format nil "~A:~A" tag (encode-term witness)))
      (:complete (format nil "complete:~A" (join-comma (mapcar #'encode-term witness))))
      (otherwise tag))))
(let ((a (normalization-automaton)))
  (loop for n from 1 to 6 do
    (dolist (term (templates n))
      (emit "V" (encode-term term)
            (multiple-value-call #'result-text (classify-protection term 32 128 a))
            (handler-case (encode-term (develop term 128))
              (search-error (e) (if (eq (search-error-code e) :leaf-limit) "limit" (error e))))
            (multiple-value-call #'result-text (exposure-trace term 3 128))
            (bool-text (finite-protected-p term a))
            (bool-text (certified-permanent-protection-p term a))
            (bool-text (compositional-protection-p term a))
            (string-downcase (symbol-name (tower-protection term)))
            (multiple-value-call #'result-text (explore-normalization term 16 128 a))))))
