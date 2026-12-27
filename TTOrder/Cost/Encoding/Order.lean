module

public import TTOrder.Cost.Encoding.Input

/-! From arbitrary axis names to the canonical names of a bit string.
The correspondence between positions and names is the supplied order.
It preserves every bond and the evaluated tensor, including when the
ordering of Fin d itself is nonstandard. -/

@[expose] public section
namespace TTOrder.Encoding

variable {I J K : Type} {n : I → ℕ} {w : List I} {c : Code K} {d p : ℕ}

def rename (e : J → I) :
    (u : List J) → {p : ℕ} → Train K n (u.map e) p → Train K (n ∘ e) u p
  | [],_,.nil => .nil
  | _ :: l,_,.cons G C => .cons G (rename e l C)

theorem rename_data (e : J → I) (u : List J) (C : Train K n (u.map e) p) :
    rights (rename e u C) = rights C ∧
    coefficients (rename e u C) = coefficients C ∧
    ∀ t, (rename e u C).bond t = C.bond t := by
  induction u generalizing p with
  | nil =>
    cases C
    exact ⟨rfl,rfl,by rintro (_|t) <;> rfl⟩
  | cons i u ih =>
    cases C with
    | cons G C =>
      obtain ⟨hr,hc,hb⟩ := ih C
      refine ⟨?_,?_,?_⟩
      · rw [rename,rights,rights,hr]
      · rw [rename,coefficients,coefficients,hc]
      rintro (_|t)
      · simp [Train.bond]
      rw [rename,Train.bond,Train.bond,hb]

theorem rename_encode (c : Code K) (e : J → I) (u : List J) (C : Train K n (u.map e) 1) :
    encode c (rename e u C) = encode c C := by
  obtain ⟨hr,hc,_⟩ := rename_data e u C
  simp only [encode,header,hr,hc,List.length_map,List.map_map]

def reindex (e : J → I) {m : J → ℕ} (h : ∀ j, m j = n (e j)) (x : Coord n) : Coord m :=
  fun j => Fin.cast (h j).symm (x (e j))

variable [Field K]

theorem rename_run (e : J → I) (u : List J) (C : Train K n (u.map e) p) (x : Coord n) :
    (rename e u C).run (fun j => x (e j)) = C.run x := by
  induction u generalizing p with
  | nil => cases C; rfl
  | cons j u ih =>
    cases C with
    | cons G C =>
      rw [rename,Train.run,Train.run,ih]

private theorem decode_named (r : Reader c) (e : Fin d ≃ I)
    (h : (List.finRange d).map e = w) (hd : 0 < d)
    (C : Train K n w 1) (hn : ∀ i, 0 < n i) (hb : ∀ t ≤ w.length, 0 < C.bond t) :
    ∃ X : Input K, ∃ f : Fin X.d ≃ I, ∃ he : ∀ j, X.n j = n (f j),
      (List.finRange X.d).map f = w ∧ Input.decode r (encode c C) = some X ∧
      (∀ t, X.train.bond t = C.bond t) ∧
      ∀ x : Coord n, X.eval (reindex f he x) = C.eval x := by
  subst w
  let u := List.finRange d
  obtain ⟨_,_,he⟩ := rename_data e u C
  have hw (t) (ht : t ≤ d) : 0 < (rename e u C).bond t := by
    rw [he]
    exact hb t (by simpa)
  let X : Input K := ⟨d,n ∘ e,rename e u C,hd,fun _ => hn _,hw⟩
  refine ⟨X,e,fun _ => rfl,rfl,(Input.decode_iff r).mpr (rename_encode c e u C).symm,he,?_⟩
  intro x
  exact congrArg (fun M : Matrix (Fin 1) (Fin 1) K => M 0 0) (rename_run e u C x)

/-- The actual decoder, applied to a train in any valid input order,
returns that train up to the prescribed renaming of its axes. -/
theorem decode_order [Fintype I] [DecidableEq I] (r : Reader c)
    (C : Train K n w 1) (hw : w ≠ []) (hd : w.Nodup) (ha : w.toFinset = Finset.univ)
    (hn : ∀ i, 0 < n i) (hb : ∀ t ≤ w.length, 0 < C.bond t) :
    ∃ X : Input K, ∃ f : Fin X.d ≃ I, ∃ he : ∀ j, X.n j = n (f j),
      (List.finRange X.d).map f = w ∧ Input.decode r (encode c C) = some X ∧
      (∀ t, X.train.bond t = C.bond t) ∧
      ∀ x : Coord n, X.eval (reindex f he x) = C.eval x := by
  have hs : Function.Surjective w.get := by
    intro i
    exact List.mem_iff_get.mp (List.mem_toFinset.mp (ha.symm ▸ Finset.mem_univ i))
  let e := Equiv.ofBijective w.get ⟨List.nodup_iff_injective_get.mp hd,hs⟩
  have he : (List.finRange w.length).map e = w := by
    rw [← List.ofFn_eq_map]
    exact List.ofFn_get w
  exact decode_named r e he (List.ne_nil_iff_length_pos.mp hw) C hn hb

end TTOrder.Encoding
