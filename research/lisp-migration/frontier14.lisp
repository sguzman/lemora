(in-package :lemora-search)
;; Grammar production order: left, right, result. Unit edges: source, result.
(defun numeric-observation-grammar (binary unit s h o cap)
  (labels ((close-mask (mask)
             (loop for old = mask do
               (dolist (rule unit)
                 (when (logbitp (first rule) mask)
                   (setf mask (logior mask (singleton (second rule))))))
               (when (= old mask) (return mask))))
           (combine (l r)
             (close-mask (loop with out = 0 for (a b c) in binary
                               when (and (logbitp a l) (logbitp b r))
                                 do (setf out (logior out (singleton c)))
                               finally (return out)))))
    (materialize-symbolic (list (close-mask (singleton s)) (close-mask (singleton h)))
                          cap #'combine (lambda (mask) (logbitp o mask)))))
(defun d-family-observation-grammar (id cap)
  (case id
    ((1 7) (numeric-observation-grammar
       '((0 0 2) (2 0 3) (0 3 4) (4 4 5) (0 5 6) (0 1 7) (6 7 8) (0 8 8) (2 8 8) (0 2 9) (9 8 8) (4 8 8) (9 0 10) (0 10 11) (11 8 8) (3 8 8) (10 8 8) (0 8 12) (0 12 13) (13 0 8) (8 8 8) (14 15 8) (6 7 16) (16 8 14) (8 8 17) (17 8 14) (14 8 14) (14 15 14) (7 8 15) (5 8 18) (18 15 19) (3 8 20) (4 8 21) (20 21 22) (22 15 19) (12 12 23) (23 21 24) (24 15 19) (19 8 19) (19 15 19) (25 25 25) (0 1 26))
       '((0 25) (25 26) (1 26) (8 26) (14 26) (15 26) (19 26)) 0 1 26 cap))
    ((2) (numeric-observation-grammar
       '((0 0 2) (2 0 3) (0 3 4) (4 2 5) (0 5 6) (0 1 7) (6 7 8) (0 8 8) (2 8 8) (0 2 9) (9 8 8) (4 8 8) (9 0 10) (0 10 11) (11 8 8) (3 8 8) (10 8 8) (0 8 12) (0 12 13) (13 0 8) (8 8 8) (14 15 8) (6 7 16) (16 8 14) (8 8 17) (17 8 14) (14 8 14) (14 15 14) (7 8 15) (5 8 18) (18 15 19) (3 8 20) (2 8 21) (20 21 22) (22 15 19) (12 12 23) (23 21 24) (24 15 19) (19 8 19) (19 15 19) (25 25 25) (0 1 26))
       '((0 25) (25 26) (1 26) (8 26) (14 26) (15 26) (19 26)) 0 1 26 cap))
    ((3) (numeric-observation-grammar
       '((0 0 2) (2 0 3) (0 3 4) (0 4 5) (5 0 6) (0 6 7) (0 1 8) (7 8 9) (0 9 9) (2 9 9) (0 2 10) (10 9 9) (4 9 9) (10 0 11) (0 11 12) (12 9 9) (3 9 9) (11 9 9) (0 9 13) (0 13 14) (14 0 9) (9 9 9) (15 16 9) (7 8 17) (17 9 15) (9 9 18) (18 9 15) (15 9 15) (15 16 15) (8 9 16) (6 9 19) (19 16 20) (4 9 21) (21 13 22) (22 16 20) (3 13 23) (9 13 24) (23 24 25) (25 16 20) (14 14 26) (26 24 27) (27 16 20) (13 24 28) (14 24 29) (28 29 30) (30 16 20) (20 9 20) (20 16 20) (31 31 31) (0 1 32))
       '((0 31) (31 32) (1 32) (9 32) (15 32) (16 32) (20 32)) 0 1 32 cap))
    ((4 6) (numeric-observation-grammar
       '((0 0 2) (2 2 3) (0 3 4) (4 0 5) (0 5 6) (0 1 7) (6 7 8) (0 8 8) (2 8 8) (0 2 9) (9 8 8) (2 0 10) (0 10 11) (11 8 8) (9 0 12) (0 12 13) (13 8 8) (10 8 8) (12 8 8) (0 8 14) (0 14 15) (15 0 8) (8 8 8) (16 17 8) (6 7 18) (18 8 16) (8 8 19) (19 8 16) (16 8 16) (16 17 16) (7 8 17) (5 8 20) (20 17 21) (3 8 22) (22 14 23) (23 17 21) (2 8 24) (14 24 25) (25 14 26) (26 17 21) (21 8 21) (21 17 21) (27 27 27) (0 1 28))
       '((0 27) (27 28) (1 28) (8 28) (16 28) (17 28) (21 28)) 0 1 28 cap))
    ((5) (numeric-observation-grammar
       '((0 0 2) (0 2 3) (3 0 4) (0 4 5) (5 0 6) (0 6 7) (0 1 8) (7 8 9) (0 9 9) (2 9 9) (3 9 9) (2 0 10) (0 10 11) (11 9 9) (5 9 9) (10 9 9) (4 9 9) (0 9 12) (0 12 13) (13 0 9) (9 9 9) (14 15 9) (7 8 16) (16 9 14) (9 9 17) (17 9 14) (14 9 14) (14 15 14) (8 9 15) (6 9 18) (18 15 19) (4 9 20) (20 12 21) (21 15 19) (2 9 22) (22 12 23) (23 12 24) (24 15 19) (9 12 25) (13 25 26) (26 12 27) (27 15 19) (12 12 28) (25 12 29) (28 29 30) (30 15 19) (19 9 19) (19 15 19) (31 31 31) (0 1 32))
       '((0 31) (31 32) (1 32) (9 32) (14 32) (15 32) (19 32)) 0 1 32 cap))
    ((8 9) (numeric-observation-grammar
       '((0 0 2) (0 2 3) (3 0 4) (0 4 5) (5 5 6) (0 6 7) (0 1 8) (7 8 9) (0 9 9) (2 9 9) (3 9 9) (2 0 10) (0 10 11) (11 9 9) (5 9 9) (10 9 9) (4 9 9) (0 9 12) (0 12 13) (13 0 9) (9 9 9) (14 15 9) (7 8 16) (16 9 14) (9 9 17) (17 9 14) (14 9 14) (14 15 14) (8 9 15) (6 9 18) (18 15 19) (4 9 20) (5 9 21) (20 21 22) (22 15 19) (2 9 23) (23 12 24) (24 21 25) (25 15 19) (9 12 26) (13 26 27) (27 21 28) (28 15 19) (12 21 29) (26 21 30) (29 30 31) (31 15 19) (19 9 19) (19 15 19) (32 32 32) (0 1 33))
       '((0 32) (32 33) (1 33) (9 33) (14 33) (15 33) (19 33)) 0 1 33 cap))
    ((10 11 12 13) (numeric-observation-grammar
       '((0 0 2) (2 0 3) (0 3 4) (4 0 5) (0 5 6) (0 1 7) (6 7 8) (0 8 8) (2 8 8) (0 2 9) (9 8 8) (4 8 8) (9 0 10) (0 10 11) (11 8 8) (3 8 8) (10 8 8) (0 8 12) (0 12 13) (13 0 8) (8 8 8) (14 15 8) (6 7 16) (16 8 14) (8 8 17) (17 8 14) (14 8 14) (14 15 14) (7 8 15) (5 8 18) (18 15 19) (3 8 20) (20 12 21) (21 15 19) (12 12 22) (22 12 23) (23 15 19) (19 8 19) (19 15 19) (24 24 24) (0 1 25))
       '((0 24) (24 25) (1 25) (8 25) (14 25) (15 25) (19 25)) 0 1 25 cap))
    (otherwise (fail :invalid-automaton))))
(defun t14-observation-grammar (cap)
  ;; Bit positions PURE H S B V SV X R A BR SA E match the Rust source.
  (let ((rules '((0 0 0) (2 2 3) (2 3 4) (2 4 5) (5 4 6) (5 4 7)
                 (4 7 7) (3 7 9) (2 8 10)
                 (7 7 8) (7 7 7) (9 8 8) (9 8 7) (10 8 8) (10 8 7)
                 (8 1 11) (11 11 11))))
    (materialize-symbolic (list 5 2) cap
      (lambda (l r)
        (loop with out = 0 for (a b c) in rules
              when (and (logbitp a l) (logbitp b r)) do (setf out (logior out (singleton c)))
              finally (return out)))
      (lambda (mask) (not (zerop (logand mask 2051)))))))
(defun t14-extended-certificate (cap)
  (let ((u (unified-frontier-certificate cap)) (a (t14-observation-grammar cap)))
    (when (and u a)
      (symbolic-product (list u (symbolic-quotient a)) cap (lambda (v) (some #'identity v))))))
(defun head-reachable-states (a start max-nodes max-leaves)
  "Finite witnessed dependency graph and least fixed point. Returns mask, completeness, nodes."
  (let* ((d (symbolic-algebra-algebra a)) (initial (singleton (symbolic-eval a start))))
    (when (or (zerop max-nodes) (> (leaves start) max-leaves))
      (return-from head-reachable-states (values initial nil 0)))
    (let ((terms (make-array 0 :adjustable t :fill-pointer 0))
          (ids (make-hash-table :test 'equal)) (eqs (make-array 0 :adjustable t :fill-pointer 0))
          (complete t))
      (labels ((intern-term (term)
                 (multiple-value-bind (id found) (gethash term ids)
                   (cond (found id)
                         ((>= (length terms) max-nodes) (setf complete nil) nil)
                         (t (let ((i (vector-push-extend term terms))) (setf (gethash term ids) i) i))))))
        (intern-term start)
        (loop for i from 0 while (< i (length terms)) do
          (let* ((term (aref terms i)) (atom term) (args nil) (successor nil))
            (loop while (app-p atom) do (push (cdr atom) args) (setf atom (car atom)))
            (let* ((deps (mapcar #'intern-term args)) (all-args (every #'integerp deps)))
              (multiple-value-bind (path found) (symbolic-head-address term)
                (when found
                  (setf successor
                    (handler-case (intern-term (contract term path max-leaves))
                      (search-error (e)
                        (if (eq (search-error-code e) :leaf-limit)
                            (progn (setf complete nil) nil) (error e)))))))
              (vector-push-extend (list (symbolic-eval a atom) deps all-args successor) eqs))))
        (let ((states (map 'vector (lambda (term) (singleton (symbolic-eval a term))) terms)))
          (loop with changed do
            (setf changed nil)
            (dotimes (i (length eqs))
              (destructuring-bind (atom deps all-args successor) (aref eqs i)
                (let ((next (aref states i)))
                  (when successor (setf next (logior next (aref states successor))))
                  (when all-args
                    (setf next (logior next (reduce (lambda (mask j) (combine-states d mask (aref states j)))
                                                    deps :initial-value (singleton atom)))))
                  (unless (= next (aref states i)) (setf (aref states i) next changed t)))))
            (unless changed (return)))
          (values (aref states 0) (or complete (= (aref states 0) (symbolic-realized a))) (length terms)))))))
