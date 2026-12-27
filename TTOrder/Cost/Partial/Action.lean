module

public import TTOrder.Cost.Partial.Menu

/-! Coordinates of the sparse update on raw input entries. -/

@[expose] public section
namespace TTOrder.Partial

open Local Oracle RawBasis Encoding
variable {K : Type} [Field K] {j m p q : ℕ} {S : Finset K}

theorem factor_eq (G : Core K m p q) (l : Mode) (z : Symbol K)
    (a b : Fin j) (x : Fin p) (y : Fin q) :
    factor j (Flat.block G,l) z a.val b.val x.val y.val =
      localMatrix G (spec m j l z) a b x y := by
  rw [factor,show (Flat.block G).1 = m from rfl,sum_range,localMatrix,Matrix.sum_apply]
  simp only [core_value,Matrix.smul_apply,smul_eq_mul]
  rfl

theorem product_eq (G : Core K m p q) (l : Mode) (z : Symbol K) (s : Perm j)
    (x : Fin j → Fin p) (y : Fin j → Fin q) :
    productAt (Flat.block G,l) z s (key x) (key y) =
      ∏ a, localMatrix G (spec m j l z) (s a) a (x a) (y a) := by
  rw [productAt,← List.prod_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
  simp only [digit,factor_eq]

theorem push_eq (G : Core K m p q) (l : Mode) (z : Symbol K) (v : List K) :
    state j p (Partial.push j (Flat.block G,l) z v) =
      shift G (spec m j l z) (state j q v) := by
  funext x
  rw [Partial.push,show (Flat.block G).2.1 = p from rfl,tabulate,act,
    show (Flat.block G).2.2.1 = q from rfl,sum_tuples]
  simp only [product_eq,shift,LinearMap.coe_mk,AddHom.coe_mk]
  rfl

end TTOrder.Partial
