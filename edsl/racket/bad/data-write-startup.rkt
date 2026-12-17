#lang s-exp "../lang.rkt"
;; 启动程序里写数据: 展开期报错 (写即重启根, 启动程序里写会自己重启自己; 只能写在反应里)
(define-plugin eager
  #:data ([count int 0])
  (update-data [count 1]))
