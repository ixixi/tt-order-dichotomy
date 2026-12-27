module

public import TTOrder.Cost.Encoding.Header
public import TTOrder.Cost.Encoding.Scalars

/-! Canonical inputs use Fin d in input order. Parsing a bit string
recovers the number of axes, their dimensions and the dependent train.
Only positive shapes and widths are accepted. The final comparison
with the original string rules out noncanonical words even for readers
specified only on the image of the coefficient code. -/

@[expose] public section
namespace TTOrder.Encoding

structure Input (K : Type) where
  d : ℕ
  n : Fin d → ℕ
  train : Train K n (List.finRange d) 1
  nonempty : 0 < d
  positive : ∀ i, 0 < n i
  bonds : ∀ t ≤ d, 0 < train.bond t

namespace Input

variable {K : Type} {c : Code K}

def eval [Field K] (x : Input K) : Tensor K x.n := x.train.eval

def write (c : Code K) (x : Input K) : Bits := encode c x.train

theorem size_bounds (c : Code K) (x : Input K) :
    let N := (write c x).length
    x.d ≤ N ∧ (∀ i, x.n i ≤ N) ∧ width x.train ≤ N ∧
      x.train.Bounded N ∧ (∀ a ∈ coefficients x.train, (c.put a).length ≤ N) :=
  input_bounds c x.train (List.nodup_finRange _) (List.toFinset_finRange _) x.positive
    (by simpa only [List.length_finRange] using x.bonds)

def dimensions (d : ℕ) (l : List ℕ) (i : Fin d) := l[i.val]?.getD 0

theorem dimensions_map {d : ℕ} (n : Fin d → ℕ) :
    dimensions d ((List.finRange d).map n) = n := by
  funext i
  simp only [dimensions,← List.ofFn_eq_map,List.getElem?_ofFn,dite_eq_left i.isLt,Fin.eta]
  rfl

def readBody (r : Reader c) (d : ℕ) (n : Fin d → ℕ) (ws : List ℕ) (s : Bits) :
    Option (Input K) :=
  if hd : 0 < d then
    if hn : ∀ i, 0 < n i then do
      let (C,t) ← readTail r n (List.finRange d) 1 ws s
      if t = [] then
        if hb : ∀ j ≤ d, 0 < C.bond j then some ⟨d,n,C,hd,hn,hb⟩ else none
      else none
    else none
  else none

theorem read_body (r : Reader c) (x : Input K) :
    readBody r x.d x.n (rights x.train) ((coefficients x.train).flatMap c.put) = some x := by
  have h := read_tail r x.train []
  rw [List.append_nil] at h
  simp only [readBody,dite_eq_left x.nonempty,dite_eq_left x.positive,h,
    Option.bind_eq_bind,Option.bind_some,ite_true,dite_eq_left x.bonds]

def parse (r : Reader c) (s : Bits) : Option (Input K) := do
  let (a,t) ← readHeader s
  readBody r a.d (dimensions a.d a.dims) a.rights t

theorem parse_write (r : Reader c) (x : Input K) : parse r (write c x) = some x := by
  simp only [parse,write,encode,read_header,Option.bind_eq_bind,Option.bind_some,shape_rights]
  dsimp only [shapeData]
  rw [List.length_finRange,dimensions_map,read_body]

def decode (r : Reader c) (s : Bits) : Option (Input K) := do
  let x ← parse r s
  if write c x = s then some x else none

theorem decode_write (r : Reader c) (x : Input K) : decode r (write c x) = some x := by
  simp [decode,parse_write]

theorem decode_iff (r : Reader c) {x : Input K} {s : Bits} :
    decode r s = some x ↔ s = write c x := by
  refine ⟨fun h => ?_,fun e => e.symm ▸ decode_write r x⟩
  cases e : parse r s with
  | none => simp [decode,e] at h
  | some y =>
    by_cases hy : write c y = s
    · have : y = x := by
        simpa only [decode,e,Option.bind_eq_bind,Option.bind_some,ite_eq_left hy,
          Option.some.injEq] using h
      exact this ▸ hy.symm
    simp [decode,e,hy] at h

theorem write_injective (r : Reader c) : Function.Injective (write c) := by
  intro x y e
  have h := decode_write r x
  rw [e,decode_write] at h
  exact (Option.some.inj h).symm

theorem reject_iff (r : Reader c) (s : Bits) :
    decode r s = none ↔ ¬∃ x, s = write c x := by
  constructor
  · rintro h ⟨x,rfl⟩
    rw [decode_write] at h
    contradiction
  intro h
  cases e : decode r s with
  | none => rfl
  | some x => exact False.elim (h ⟨x,(decode_iff r).mp e⟩)

theorem read_bounds (r : Reader c) {x : Input K} {s : Bits} (h : decode r s = some x) :
    x.d ≤ s.length ∧ (∀ i, x.n i ≤ s.length) ∧ width x.train ≤ s.length ∧
      x.train.Bounded s.length ∧
      ∀ a ∈ coefficients x.train, (c.put a).length ≤ s.length := by
  rw [(decode_iff r).mp h]
  exact size_bounds c x

/-- Even if the suffix is itself a well-formed input, trailing bits
after the declared cores cause rejection. -/
theorem reject_suffix (r : Reader c) (x : Input K) {s : Bits} (hs : s ≠ []) :
    decode r (write c x ++ s) = none := by
  have h : parse r (write c x ++ s) = none := by
    simp only [parse,write,encode,List.append_assoc,read_header,Option.bind_eq_bind,
      Option.bind_some,shape_rights]
    dsimp only [shapeData]
    rw [List.length_finRange,dimensions_map]
    simp only [readBody,dite_eq_left x.nonempty,dite_eq_left x.positive,read_tail,
      Option.bind_eq_bind,Option.bind_some,ite_eq_right hs]
  simp [decode,h]

theorem rational_bounds {x : Input ℚ} {s : Bits} (h : decode ratReader s = some x)
    {q : ℚ} (hq : q ∈ coefficients x.train) :
    (q.num.natAbs + 1).bits.length ≤ s.length ∧ (q.den + 1).bits.length ≤ s.length := by
  have he := (read_bounds ratReader h).2.2.2.2 q hq
  rw [rational_length] at he
  omega

end Input
end TTOrder.Encoding
