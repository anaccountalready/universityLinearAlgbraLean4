# Test
![使用mathlib4作为依赖
https://github.com/leanprover-community/mathlib4/wiki/Using-mathlib4-as-a-dependency]
编译运行mathlib4：
获得预编译的文件olean: `lake exe cache get`可以加快build，如果报错，尝试`lake clean`或者`rm -rf .lake`后再`lake exe cache get!`

帮助文档查看命令`lake exe cache`

build : `lake build`
build and run all tests : `lake test`

build a particular file :`lake build Mathlib.Import.Path`

-- 添加新的lean文件，需要update 项目名的lean文件
lake exe mk_all
# problem
1. build failed : xx\xx\.elan\toolchains\leanprover--lean4---v4.16.0\bin\clang.exe : unspecified system_category error (error code : 87)
Some required builds logged failures
- test
error : build failed
solution1 : 重新下载了v4.16.0这个确实下载成功了

记录流程：
    当我把mathlib的修改都丢弃了，不再有warning之后
    1. lake clean后
    2. lake exe cache get（第一次总是不成功:说那个proofwidget有问题，再运行一遍lake exe cache get就可以了）
    3. lake build 更快了信息里面还有npm的事
    我在toml中把所有版本改成4.16还是不行

更改后的lakefile.toml
```toml
name = "Test"
version = "0.1.0"
defaultTargets = ["test"]


[[lean_lib]]
name = "Test"

[[lean_exe]]
name = "test"
root = "Main"
buildType = "debug"

[[require]]
name = "Cli"
git = "https://github.com/leanprover/lean4-cli.git"
rev = "v4.16.0"

[[require]]
name = "batteries"
git = "https://github.com/leanprover-community/batteries.git"
rev = "v4.16.0"

[[require]]
name = "aesop"
git = "https://github.com/leanprover-community/aesop.git"
rev = "v4.16.0"


[[require]]
name = "Qq" 
git = "https://github.com/leanprover-community/quote4.git"
rev = "v4.16.0"

[[require]]
name = "importGraph"
git = "https://github.com/leanprover-community/import-graph.git"
rev = "v4.16.0"

[[require]]
name = "proofwidgets"
git = "https://github.com/leanprover-community/ProofWidgets4.git"
rev = "v0.0.51"


[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4.git"
rev = "v4.16.0"

[[require]]
name = "plausible"
git = "https://github.com/leanprover-community/plausible.git"
rev = "v4.16.0"
```