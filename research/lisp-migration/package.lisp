(defpackage :lemora-search
  (:use :cl)
  (:shadow :step)
  (:export :app :hole :hole-p :app-p :leaves :redexes :contract :step
           :reachable :erase-term :protected-p :explore :parse-term :encode-term
           :enumerate-trees :mark-origin :*orders* :search-error :search-error-code))
