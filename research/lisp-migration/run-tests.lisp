(require :asdf)
(asdf:load-asd (merge-pathnames "lemora-search.asd" *load-truename*))
(asdf:test-system "lemora-search")
