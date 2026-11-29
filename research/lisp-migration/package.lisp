(defpackage :lemora-search
  (:use :cl)
  (:shadow :step)
  (:export :app :term-at :hole :hole-p :app-p :leaves :redexes :contract :step
           :reachable :erase-term :protected-p :explore :parse-term :encode-term
           :enumerate-trees :mark-origin :*orders* :make-automaton :automaton-n :automaton-leaf :op :accepted-p
           :automaton-eval :realized :split-states :split-event-p :s-step-pairs
           :s-forward-closed-p :s-excludes-event-p :normal-form-states :certified-divergent-states
           :language-bound :automaton-intersection :language-equivalent-p :normalization-automaton :normalizes-p
           :make-symbolic-algebra :symbolic-algebra-algebra :symbolic-algebra-holes
           :symbolic-eval :symbolic-realized :symbolic-step-pairs :unsafe-states
           :protection-kernel :certifies-p :backward-closed-p :compositional-algebra
           :symbolic-quotient :minimal-compositional-algebra :symbolic-language-equivalent-p
           :audit-mark-union :uncertified-mark-addresses :invariant-slice-event :future-states :explore-certified :explore-normalization :classify-protection
           :develop :exposure-trace :exposure-probe :finite-protected-p
           :certified-permanent-protection-p :compositional-protection-p :tower-protection
           :one-step-states :symbolic-preimage :head-shield-algebra :head-shield-materialize
           :contextual-preorder :compressed-reflexive-preimage :compositional-closure
           :alternating-safety-extension :crossing-count :protection-invariant-p
           :delayed-protection-seed :delayed-protection-family :head-predecessor :entry-distance :algebra-accepts-p
           :independent-mark-audit :all-single-markings :union-origin-completion
           :f3-seed :f3-recurrence-algebra :frontier-tower :frontier-head-family
           :frontier-observation-algebra :observation-relations :observation-audit
           :observation-safety-kernel :unified-frontier-certificate :head-observation-search
           :d-family-observation-grammar :t14-observation-grammar :t14-extended-certificate
           :head-reachable-states :origin-exposure :classify-origins :qqq :qqq-shield :reaches-qqq-shield :audit-compositional
           :zachos-seed :zachos-event :zachos-config-states :zachos-config-event :compositional-states
           :read-compact-machine :read-compact-witness :verify-compact :write-compact-machine :write-compact-witness :generate-compact-witness :parse-parenthesized :compact-error :compact-reason
           :search-error :search-error-code))
