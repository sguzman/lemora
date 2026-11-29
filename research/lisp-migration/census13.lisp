(require :asdf)
(asdf:load-asd (merge-pathnames "lemora-search.asd" *load-truename*))
(asdf:load-system "lemora-search")
(in-package :lemora-search)
;; Reproduce the existing W2-BM census, not a new frontier.
;; Exact fixtures from FRONTIER13.md (run 46174805978).
(defparameter *expected-residuals*
  '(("AAASASSSAASAAASSSAASSSASH0;" 12 40 10392)
    ("AAASASSSAASAASAASSSASSASH0;" 12 38 12000)
    ("AAASASSSAASAASASAASSSSASH0;" 12 40 9366)
    ("AAASASSSAASAASAASSASSSASH0;" 12 40 5328)
    ("AAASASSSAASAASAASASSSSASH0;" 12 40 8560)
    ("AAASASSSAASAASAAASSSSSASH0;" 12 40 5327)
    ("AAASASSSAASAAASASSASSSASH0;" 12 40 10398)
    ("AAASASSSAASAAAASSSASSSASH0;" 12 40 3437)
    ("AAASASSSAASAAAASASSSSSASH0;" 12 40 3246)
    ("AAASASSASSAASAASAASSSSASH0;" 12 36 12000)
    ("AAAASSSASSAASAASAASSSSASH0;" 12 40 3713)
    ("AAAASASSSSAASAASAASSSSASH0;" 12 40 3379)
    ("AAAASSSASAASAASAASSSSASH0;S" 11 35 12000)
    ("AAAASASASASSASASASSASASSH0;" 12 21 12000)))
(let* ((norm (normalization-automaton))
       (cert (symbolic-quotient (compositional-closure (unified-frontier-certificate 1000) 1000)))
       (accept (accepting-mask (symbolic-algebra-algebra cert)))
       (total 0) (divergent 0) (exposed 0) (certified 0) (rescued 0) (unknown 0)
       (residuals nil)
       (levels (make-array 13)))
  ;; Cache only sizes 1..12; stream size 13 as in the Rust census.
  (setf (aref levels 1) (list (cons :s (automaton-leaf norm))))
  (loop for n from 2 below 13 do
    (setf (aref levels n)
      (loop for i from 1 below n append
        (loop for l in (aref levels i) append
          (loop for r in (aref levels (- n i))
                collect (cons (app (car l) (car r)) (op norm (cdr l) (cdr r))))))))
  (loop for i from 1 below 13 do
    (dolist (l (aref levels i))
      (dolist (r (aref levels (- 13 i)))
        (incf total)
        (unless (accepted-p norm (op norm (cdr l) (cdr r)))
          (incf divergent)
          (let ((term (app (car l) (car r))))
            (multiple-value-bind (verdict rounds nodes) (classify-origins cert term 40 12000)
              (loop for v across verdict for k from 0 do
                (ecase v
                  (:exposed (incf exposed))
                  (:certified (incf certified))
                  (:unknown
                   (let* ((marked (mark-origin term k))
                          (hit (some (lambda (cap)
                                       (not (zerop (logand accept
                                          (head-reachable-states cert marked cap 512)))))
                                     '(8 32 128))))
                     (if hit (incf rescued)
                         (progn
                           (incf unknown)
                           (push (list (encode-term marked) k rounds nodes) residuals))))))))))))
    (format t "CENSUS_SPLIT ~D total=~D divergent=~D unknown=~D~%" i total divergent unknown)
    (finish-output))
  (let ((actual (list total divergent exposed certified rescued unknown)))
    (format t "CENSUS13 ~{~D~^ ~}~%" actual)
    (unless (equal actual '(208012 119946 1483251 76033 0 14))
      (error "Historical census mismatch: ~S" actual)))
  (unless (and (= (length residuals) (length *expected-residuals*))
               (every (lambda (r) (member r *expected-residuals* :test #'equal)) residuals)
               (every (lambda (r) (member r residuals :test #'equal)) *expected-residuals*))
    (error "Residual identities or resource accounting differ: ~S" residuals))
  (dolist (r *expected-residuals*) (format t "RESIDUAL13 ~{~A~^ ~}~%" r))
  (format t "CENSUS13_EXACT_PASS~%"))
