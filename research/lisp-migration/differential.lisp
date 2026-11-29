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

(defun three-templates (n)
  (if (= n 1) (list :s (hole 0) (hole 1))
      (loop for i from 1 below n append
        (loop for l in (three-templates i) append
          (loop for r in (three-templates (- n i)) collect (app l r))))))
(let* ((a (make-symbolic-algebra (make-automaton 0 '((1 0 1) (2 1 1) (1 0 0)) '(nil t nil)) '(1 2)))
       (d (symbolic-algebra-algebra a))
       (p (symbolic-preimage a nil 5000)) (r (symbolic-preimage a t 5000))
       (q (symbolic-quotient r)))
  (flet ((accept (m term) (bool-text (accepted-p (symbolic-algebra-algebra m) (symbolic-eval m term)))))
    (loop for n from 1 to 5 do
      (dolist (term (three-templates n))
        (emit "W" (encode-term term) (one-step-states a term)
              (accept p term) (accept r term) (accept q term)
              (multiple-value-bind (v w) (future-states d term '(3 6) 12 32)
                (if (eq v :exact) (format nil "exact:~D" w) (result-text v w))))))))
(let* ((h (head-shield-algebra)) (g (head-shield-materialize 1 300 h))
       (gq (symbolic-quotient g)) (gp (symbolic-preimage gq t 1500))
       (gpq (symbolic-quotient gp)))
  (flet ((n (a) (automaton-n (symbolic-algebra-algebra a)))
         (count-accept (a) (logcount (accepting-mask (symbolic-algebra-algebra a)))))
    (emit "H" (automaton-n h) (logcount (accepting-mask h))
          (n g) (count-accept g) (n gq) (n gp) (count-accept gp) (n gpq)))
  (loop for m in (list gq gpq) for i from 0 for d = (symbolic-algebra-algebra m) do
    (dotimes (j (automaton-n d))
      (emit "J" i j (bool-text (accepted-p d j))
            (join-comma (loop for k below (automaton-n d) collect (op d j k)))))))

(let* ((g (symbolic-quotient (head-shield-materialize 1 300)))
       (raw (compressed-reflexive-preimage g 1000))
       (p (symbolic-quotient raw))
       (c (compositional-closure p 1000))
       (j (symbolic-quotient c))
       (d (symbolic-algebra-algebra j)))
  (flet ((n (a) (automaton-n (symbolic-algebra-algebra a))))
    (emit "K" (n raw) (n p) (n c) (n j) (crossing-count j t)
          (crossing-count j nil) (bool-text (protection-invariant-p j))))
  (loop for mask across (contextual-preorder g) for i from 0 do
    (emit "L" i (bits-text mask 26)))
  (dotimes (i (automaton-n d))
    (emit "X" i (bool-text (accepted-p d i))
          (join-comma (loop for q below (automaton-n d) collect (op d i q)))))
  (loop for n from 0 to 5 for term = (delayed-protection-family n 1000) do
    (dolist (depth (list 0 n))
      (dolist (cap '(1 10000))
        (emit "Y" n depth cap
              (multiple-value-bind (v k) (entry-distance g term depth cap 1000)
                (if (eq v :exact) (format nil "exact:~D" k) (string-downcase (symbol-name v))))
              (multiple-value-bind (v k w) (head-predecessor g term depth 1000)
                (if (eq v :unknown) "unknown" (format nil "~A:~D:~A" (string-downcase (symbol-name v)) k (encode-term w))))
              (bool-text (algebra-accepts-p j term)))))))

(let* ((f (f3-recurrence-algebra 1 100)) (o (frontier-observation-algebra 1))
       (u (unified-frontier-certificate 1000))
       (c (symbolic-quotient (compositional-closure u 1000)))
       (b (all-single-markings u 1000)) (v (union-origin-completion u 1000)))
  (loop for a in (list f o u c b v) for i from 0 for d = (symbolic-algebra-algebra a) do
    (when (< i 4) (apply #'emit "F" i (automaton-n d) (logcount (accepting-mask d)) (observation-audit a)))
    (dotimes (q (automaton-n d))
      (emit "G" i q (bool-text (accepted-p d q))
            (join-comma (loop for k below (automaton-n d) collect (op d q k))))))
  (loop for a in (list u c) for i from 0 do
    (apply #'emit "D" i (independent-mark-audit a 4000)))
  (dotimes (i 5) (dotimes (j 5)
    (let ((term (frontier-head-family i j (hole 0))))
      (emit "Z" i j (encode-term term) (bool-text (algebra-accepts-p o term)))))))
(loop for n from 1 to 6 do
  (dolist (term (enumerate-trees n))
    (dotimes (k n)
      (let ((m (mark-origin term k)))
        (emit "N" (encode-term m)
              (multiple-value-bind (v w) (head-observation-search m 32 128)
                (ecase v
                  (:protected (format nil "protected:~D" w))
                  (:exposed (format nil "exposed:~A" (encode-term w)))
                  (:unknown "unknown"))))))))

(let* ((e (t14-extended-certificate 1000)) (c (symbolic-quotient (compositional-closure e 1000)))
       (models (append (list (t14-observation-grammar 100) e c)
                       (loop for id from 1 to 13 collect (d-family-observation-grammar id 100)))))
  (loop for a in models for i from 0 for d = (symbolic-algebra-algebra a) do
    (apply #'emit "AA" i (automaton-n d) (logcount (accepting-mask d)) (observation-audit a))
    (dotimes (q (automaton-n d))
      (emit "AB" i q (bool-text (accepted-p d q))
            (join-comma (loop for k below (automaton-n d) collect (op d q k)))))))
(let ((a (make-symbolic-algebra
           (make-automaton 0 (loop for i below 7 collect (loop for j below 7 collect (mod (+ (* 2 i) (* 3 j) 1) 7)))
                           (make-list 7 :initial-element nil)) '(1))))
  (loop for n from 1 to 6 do
    (dolist (term (enumerate-trees n))
      (dotimes (k n)
        (let ((m (mark-origin term k)))
          (dolist (cap '(0 1 100))
            (multiple-value-bind (mask complete nodes) (head-reachable-states a m cap 100)
              (emit "AC" (encode-term m) cap mask (bool-text complete) nodes))))))))

(let ((g (symbolic-quotient (head-shield-materialize 1 300))))
  (loop for n from 1 to 8 do
    (dolist (term (enumerate-trees n))
      (dolist (cap '(1 64 2000))
        (multiple-value-bind (mask rounds nodes complete) (origin-exposure term 8 cap)
          (emit "AD" (encode-term term) cap mask rounds nodes (bool-text complete))))
      (when (<= n 5)
        (dolist (cap '(1 1000))
          (multiple-value-bind (verdict rounds nodes) (classify-origins g term 8 cap)
            (emit "AE" (encode-term term) cap
                  (map 'string (lambda (x) (ecase x (:certified #\C) (:exposed #\E) (:unknown #\U))) verdict)
                  rounds nodes)))))))

(defun config-text (v m)
  (if (eq v :exact) (format nil "exact:~D" m) (string-downcase (symbol-name v))))
(let ((a (make-automaton 1 '((0 1) (1 0)) '(nil t))))
  (loop for n from 1 to 8 do
    (dolist (term (enumerate-trees n))
      (emit "AF" (encode-term term) (bool-text (qqq term))
            (multiple-value-call #'config-text (compositional-states a term 100)))
      (when (<= n 6)
        (dotimes (k n)
          (let ((m (mark-origin term k)))
            (emit "AG" (encode-term m) (bool-text (qqq-shield m))
                  (bool-text (reaches-qqq-shield m 8 256))))))))
  (dotimes (k 5) (dotimes (l 5)
    (let ((term (app (app :s (frontier-tower 2)) (app (frontier-tower k) (frontier-tower l)))))
      (dolist (cap '(0 100))
        (emit "AH" k l cap (multiple-value-call #'config-text (zachos-config-states a term cap)))))))
  (apply #'emit "AI" (audit-compositional 100))
  (emit "AJ" (string-downcase (symbol-name (zachos-event a 0)))
        (string-downcase (symbol-name (zachos-event a 100)))))
