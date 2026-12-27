module

public import TTOrder.Cost.Encoding.Bits

/-! Serialization of the given train. Axes are named by their positions
in the supplied input order. The two implicit boundary widths are one.
Each physical slice is listed in row-major order. -/

@[expose] public section
namespace TTOrder.Encoding

/-- Individual coefficient words. For size bounds the words only have
to be nonempty. Parsing their concatenation uses a separate reader. -/
structure Code (K : Type) where
  put : K → Bits
  injective : Function.Injective put
  pos : ∀ x, 0 < (put x).length

variable {I K : Type} {n : I → ℕ} {w : List I} {m p q : ℕ}

abbrev Core (K : Type) (m p q : ℕ) := Fin m → Matrix (Fin p) (Fin q) K

def index (x : Fin m) (i : Fin p) (j : Fin q) : Fin (m*p*q) :=
  finProdFinEquiv (finProdFinEquiv (x,i),j)

def entries (G : Core K m p q) : List K :=
  List.ofFn fun a : Fin (m*p*q) =>
    let u := finProdFinEquiv.symm a
    let v := finProdFinEquiv.symm u.1
    G v.1 v.2 u.2

theorem entries_length (G : Core K m p q) : (entries G).length = m*p*q :=
  List.length_ofFn

theorem entry_at (G : Core K m p q) (x : Fin m) (i : Fin p) (j : Fin q) :
    (entries G)[(index x i j).val]? = some (G x i j) := by
  rw [List.getElem?_eq_getElem (by rw [entries_length]; exact (index x i j).isLt)]
  unfold entries
  rw [List.getElem_ofFn]
  simp only [Fin.eta,index,Equiv.symm_apply_apply]

theorem entry_mem (G : Core K m p q) (x : Fin m) (i : Fin p) (j : Fin q) :
    G x i j ∈ entries G := List.mem_of_getElem? (entry_at G x i j)

/-- The right width of every core, including the implicit final one. -/
def rights : {w : List I} → {p : ℕ} → Train K n w p → List ℕ
  | _,_,.nil => []
  | _,_,.cons (t := t) _ C => t :: rights C

def coefficients : {w : List I} → {p : ℕ} → Train K n w p → List K
  | _,_,.nil => []
  | _,_,.cons G C => entries G ++ coefficients C

theorem rights_length (C : Train K n w p) : (rights C).length = w.length := by
  induction C with
  | nil => rfl
  | cons G C ih => simp [rights,ih]

theorem rights_get (C : Train K n w p) {t : ℕ} (h : t < w.length) :
    (rights C)[t]? = some (C.bond (t+1)) := by
  induction C generalizing t with
  | nil => simp at h
  | cons G C ih =>
    cases t with
    | zero => simp [rights,Train.bond]
    | succ t =>
      simp only [List.length_cons,Nat.succ_lt_succ_iff] at h
      exact ih h

theorem final_bond (C : Train K n w p) : C.bond w.length = 1 := by
  induction C with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem rights_last (C : Train K n w p) (hw : w ≠ []) :
    (rights C).dropLast ++ [1] = rights C := by
  have hn := List.ne_nil_iff_length_pos.mpr
    ((List.ne_nil_iff_length_pos.mp hw).trans_eq (rights_length C).symm)
  have hl : (rights C).getLast hn = 1 := by
    have ht := List.ne_nil_iff_length_pos.mp hw
    have he := rights_get C (show w.length - 1 < w.length by omega)
    rw [Nat.sub_add_cancel ht,final_bond] at he
    rwa [← rights_length C,← List.getLast?_eq_getElem?,List.getLast?_eq_some_getLast hn,Option.some.injEq] at he
  simpa [hl] using List.dropLast_append_getLast hn

/-- Axis count, axis dimensions and intermediate widths. -/
def header (C : Train K n w p) : Bits :=
  natCode w.length ++ (w.map n).flatMap natCode ++ (rights C).dropLast.flatMap natCode

def encode (c : Code K) (C : Train K n w 1) : Bits :=
  header C ++ (coefficients C).flatMap c.put

def width (C : Train K n w p) : ℕ := (Finset.range (w.length + 1)).sup C.bond

theorem bond_le_width (C : Train K n w p) {t : ℕ} (ht : t ≤ w.length) :
    C.bond t ≤ width C := Finset.le_sup (f := C.bond) (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr ht))

end TTOrder.Encoding
