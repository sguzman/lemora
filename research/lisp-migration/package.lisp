(defpackage :lemora-search
  (:use :cl)
  (:shadow :step)
  (:export :app :hole :hole-p :app-p :leaves :redexes :contract :step
           :reachable :erase-term :protected-p :explore :parse-term :encode-term
           :enumerate-trees :mark-origin :*orders* :make-automaton :automaton-n :automaton-leaf :op :accepted-p
           :automaton-eval :realized :split-states :split-event-p :s-step-pairs
           :s-forward-closed-p :s-excludes-event-p :normal-form-states :certified-divergent-states
           :language-bound :automaton-intersection :language-equivalent-p :normalization-automaton :normalizes-p
           :search-error :search-error-code))
