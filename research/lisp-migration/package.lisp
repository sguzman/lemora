(defpackage :lemora-search
  (:use :cl)
  (:shadow :step)
  (:export :app :hole :hole-p :app-p :leaves :redexes :contract :step
           :reachable :erase-term :protected-p :explore :parse-term :encode-term
           :enumerate-trees :mark-origin :*orders* :make-automaton :automaton-n :automaton-leaf :op :accepted-p
           :automaton-eval :realized :split-states :split-event-p :s-step-pairs
           :s-forward-closed-p :s-excludes-event-p :normal-form-states :certified-divergent-states
           :language-bound :automaton-intersection :language-equivalent-p :normalization-automaton :normalizes-p
           :make-symbolic-algebra :symbolic-algebra-algebra :symbolic-algebra-holes
           :symbolic-eval :symbolic-realized :symbolic-step-pairs :unsafe-states
           :protection-kernel :certifies-p :backward-closed-p :compositional-algebra
           :symbolic-quotient :minimal-compositional-algebra :symbolic-language-equivalent-p
           :audit-mark-union :search-error :search-error-code))
