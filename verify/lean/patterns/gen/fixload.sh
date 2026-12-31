# main is looked for among the functions of the trees: a main that the compiler refused has no events, and the machine ran function 0 instead (machine-gaps.txt, KO)
sed -i 's/main := (q.fnames.findIdx? (· == "main")).getD mains/main := (p.fs.findIdx? (·.name == "main")).getD mains/' ../w/one/Ku/Load.lean
