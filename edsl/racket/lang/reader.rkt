;;; #lang cordis-edsl: 仓库外的插件文件的第一行. 要先把 racket/ 登记成 collection cordis-edsl:
;;;   raco link -n cordis-edsl <edsl>/racket
;;; pack.mjs 打包时自己临时登记, 不需要这一步; 编辑器 (DrRacket 等) 里打开文件才需要.
(module reader syntax/module-reader cordis-edsl/lang)
