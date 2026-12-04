#lang s-exp "../lang.rkt"
;; platform-case 没有为目标平台 (linux) 写子句, 也没有 else: 生成失败
(define-plugin win-only
  (platform-case
   [(win32) (fail "windows")]))
