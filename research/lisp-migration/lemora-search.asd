(asdf:defsystem "lemora-search"
  :version "0.1.0"
  :serial t
  :components ((:file "package") (:file "kernel") (:file "automata") (:file "symbolic-algebra") (:file "protection") (:file "preimage") (:file "extensions") (:file "frontier") (:file "frontier14") (:file "provenance") (:file "legacy-classifiers") (:file "compact"))
  :in-order-to ((asdf:test-op (asdf:test-op "lemora-search/tests"))))
(asdf:defsystem "lemora-search/cli"
  :depends-on ("lemora-search")
  :serial t
  :components ((:file "cli")))
(asdf:defsystem "lemora-search/tests"
  :depends-on ("lemora-search" "fiveam")
  :serial t
  :components ((:file "tests"))
  :perform (asdf:test-op (op system)
             (declare (ignore op system))
             (uiop:symbol-call :lemora-search-tests :run-tests)))
