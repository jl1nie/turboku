# elem .near の範囲

前のメモで残り分岐とした .near は、Mean が生ポインタの隣を指す時の事象です。Fits.stepTy は .elem .near を none とし、現行 Shape の対象外です。新規 EventPutNearShape.lean に shape_way_no_near、shape_place_no_near、typed_elem_not_near を証明しました。型が付く put で要求される notNear はこの補題から出せます（Site は未変更）。これはコンパイラの生ポインタ全般の安全性を証明したものではありません。Lean 4.37.1 個別ビルド成功、#print axioms に sorryAx なし。
