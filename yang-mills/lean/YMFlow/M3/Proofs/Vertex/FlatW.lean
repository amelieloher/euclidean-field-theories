module

public import YMFlow.M3.Proofs.Vertex.FlatH
public import YMFlow.M3.Proofs.Vertex.Sym
public import YMFlow.Lib.SUChart.PI1

/-!
# l.vertex, helper: the gauge identity of `Φ'''` at the flat field

`Σ_i (Φ'''((x-e_i,i),e₁,e₂) - Φ'''((x,i),e₁,e₂))[Z,Y₁,Y₂] = ½ 𝔠(Z,Y₁,Y₂) K(e₁,e₂)(χ_{e₁}(x) - χ_{e₂}(x))` at `t = 0`, with
`χ_e = 1_{e₋} + 1_{e₊}` (`flat_ward`), for local terms with the Hessian `K ⟨·,·⟩`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Vertex

open YMFlow

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-! ## Multilinearity -/

/-- The directions as fields on the links of a term, linearly. -/
def dirL (X : Lie N) (t : ℝ) (S : Finset (Link ℤ)) (e : Link ℤ) : Lie N →ₗ[ℝ] (S → Lie N) where
  toFun Y := Lib.Taylor.restr X t S (atLink e Y)
  map_add' Y Y' := by
    rw [← Lib.Taylor.restr_add]; congr 1; funext f
    by_cases h : f = e
    · subst h; simp [atLink]
    · simp [atLink, h]
  map_smul' r Y := by
    rw [RingHom.id_apply, ← Lib.Taylor.restr_smul]; congr 1; funext f
    by_cases h : f = e
    · subst h; simp [atLink]
    · simp [atLink, h]

/-- One term as a multilinear map of the directions. -/
def termM (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (p : Pt ℤ × Finset (Link ℤ)) {k : ℕ} (es : Fin k → Link ℤ) :
    MultilinearMap ℝ (fun _ : Fin k => Lie N) ℝ :=
  (iteratedFDeriv ℝ k (Lib.Taylor.chartT W X t p) 0).toMultilinearMap.compLinearMap
    fun i => dirL X t (shiftLinks p.1 p.2) (es i)

theorem termM_apply (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (p : Pt ℤ × Finset (Link ℤ)) {k : ℕ}
    (es : Fin k → Link ℤ) (Ys : Fin k → Lie N) : termM W X t p es Ys = dirDeriv (Lib.Taylor.tTerm W X t p) 0 es Ys :=
  (Lib.Taylor.dirDeriv_tTerm W X t p es Ys).symm

theorem summable_termM (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) {k : ℕ} [NeZero k]
    (es : Fin k → Link ℤ) (Ys : Fin k → Lie N) : Summable fun p => termM W X t p es Ys :=
  (Lib.Taylor.summable_dirDeriv_tTerm W X t es Ys).congr fun p => (termM_apply W X t p es Ys).symm

theorem transDerivW_termM (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) {k : ℕ} [NeZero k]
    (es : Fin k → Link ℤ) (Ys : Fin k → Lie N) : transDerivW W X t es Ys = ∑' p, termM W X t p es Ys :=
  tsum_congr fun p => (termM_apply W X t p es Ys).symm

/-- The vertex as a multilinear map of the directions. -/
def vertM (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) {k : ℕ} [NeZero k] (es : Fin k → Link ℤ) :
    MultilinearMap ℝ (fun _ : Fin k => Lie N) ℝ where
  toFun Ys := ∑' p, termM W X t p es Ys
  map_update_add' Ys i Y Y' := by
    simp only [MultilinearMap.map_update_add]
    exact (summable_termM W X t es _).tsum_add (summable_termM W X t es _)
  map_update_smul' Ys i r Y := by
    simp only [MultilinearMap.map_update_smul, smul_eq_mul]
    exact tsum_mul_left

theorem vertM_apply (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) {k : ℕ} [NeZero k] (es : Fin k → Link ℤ)
    (Ys : Fin k → Lie N) : vertM W X t es Ys = transDerivW W X t es Ys := (transDerivW_termM W X t es Ys).symm

theorem Phi3_zero_t (W : LocalTerms N c Cj) (X : Lie N) (e : Fin 3 → Link ℤ) (Y : Fin 3 → Lie N) :
    Phi3 W X 0 e Y = vertM W X 0 e Y := by
  rw [Lib.Ward.Phi3_eq, vertM_apply]
  congr 1
  funext b
  rw [Lib.Misc.Upsilon_zero, Lib.SUChart.matAct_one]

/-- The expansion of the last slot in the basis. -/
theorem vertM_last (W : LocalTerms N c Cj) (X : Lie N) (es : Fin 3 → Link ℤ) (Y Y' V : Lie N) :
    ∑ γ, vertM W X 0 es ![Y, Y', lieBasis N γ] * inner ℝ (lieBasis N γ) V = vertM W X 0 es ![Y, Y', V] := by
  have hu : ∀ V : Lie N, (![Y, Y', V] : Fin 3 → Lie N) = Function.update ![Y, Y', 0] 2 V := fun V => by
    funext m; fin_cases m <;> simp [Function.update]
  rw [hu V]
  conv_rhs => rw [← (lieBasis N).sum_repr' V]
  rw [MultilinearMap.map_update_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [MultilinearMap.map_update_smul, smul_eq_mul, ← hu, mul_comm]

/-! ## The identity -/

/-- `χ_e(x) = 1[x = e₋] + 1[x = e₊]`. -/
def chiE (e : Link ℤ) (x : Pt ℤ) : ℝ := (if e.1 = x then 1 else 0) + if e.tgt = x then 1 else 0

theorem endsZ_add (x : Pt ℤ) (Z : Lie N) (k : Link ℤ) : (Lib.Taylor.endsZ x Z k).1 + (Lib.Taylor.endsZ x Z k).2 = chiE k x • Z := by
  simp only [Lib.Taylor.endsZ, chiE, Pi.single_apply, add_smul, ite_smul, one_smul, zero_smul]

theorem endsZ_sub (x : Pt ℤ) (Z : Lie N) (k : Link ℤ) : (Lib.Taylor.endsZ x Z k).2 - (Lib.Taylor.endsZ x Z k).1 =
    ((if k.tgt = x then 1 else 0) - (if k.1 = x then 1 else 0) : ℝ) • Z := by
  simp only [Lib.Taylor.endsZ, Pi.single_apply, sub_smul, ite_smul, one_smul, zero_smul]

theorem br_smul (X : Lie N) (r : ℝ) (Z : Lie N) : Lib.SUChart.br X (r • Z) = r • Lib.SUChart.br X Z := (Lib.SUChart.brLin X).map_smul r Z

theorem chiE_off {e : Link ℤ} {x : Pt ℤ} (h : e ∉ Lib.Misc.sL x) : chiE e x = 0 := by
  rw [Lib.Misc.mem_Sx_iff, not_or] at h
  simp [chiE, h.1, h.2]

theorem sum_linksAt (x : Pt ℤ) (f : Link ℤ → ℝ) :
    ∑ k ∈ Lib.Misc.sL x, f k * ((if k.tgt = x then 1 else 0) - (if k.1 = x then 1 else 0)) =
      ∑ i : Dir, (f (x - unit i, i) - f (x, i)) := by
  have h1 : ∑ k ∈ Lib.Misc.sL x, (if k.tgt = x then f k else 0) = ∑ i : Dir, f (x - unit i, i) := by
    rw [← Finset.sum_filter]
    have : (Lib.Misc.sL x).filter (fun k => k.tgt = x) = Finset.univ.image fun i : Dir => ((x - unit i, i) : Link ℤ) := by
      ext k
      simp only [Finset.mem_filter, Lib.Misc.mem_Sx_iff, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨-, h⟩
        exact ⟨k.2, Prod.ext (by rw [← h]; simp [Link.tgt]) rfl⟩
      · rintro ⟨i, rfl⟩
        have : Link.tgt ((x - unit i, i) : Link ℤ) = x := by simp [Link.tgt]
        exact ⟨Or.inr this, this⟩
    rw [this, Finset.sum_image fun i _ j _ h => congrArg Prod.snd h]
  have h2 : ∑ k ∈ Lib.Misc.sL x, (if k.1 = x then f k else 0) = ∑ i : Dir, f (x, i) := by
    rw [← Finset.sum_filter]
    have : (Lib.Misc.sL x).filter (fun k => k.1 = x) = Finset.univ.image fun i : Dir => ((x, i) : Link ℤ) := by
      ext k
      simp only [Finset.mem_filter, Lib.Misc.mem_Sx_iff, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨-, h⟩
        exact ⟨k.2, Prod.ext h.symm rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨Or.inl rfl, rfl⟩
    rw [this, Finset.sum_image fun i _ j _ h => congrArg Prod.snd h]
  rw [Finset.sum_sub_distrib, ← h1, ← h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

/-- The terms of the identity with a derivative of `𝒟`. -/
theorem stat_second (W : LocalTerms N c Cj) (X : Lie N) (Kq : Kern)
    (hK : ∀ e e' Y Y', W.hessian e e' Y Y' = Kq e e' * inner ℝ Y Y') (x : Pt ℤ) (Z : Lie N)
    (e e' : Link ℤ) (Y Y' : Lie N) :
    ∑ k ∈ Lib.Misc.sL x, ∑ γ : LieIdx N,
      (∑' p, Lib.Taylor.dD (Lib.Taylor.tTerm W X 0 p) 0 [(e, Y), (k, lieBasis N γ)]) * Lib.Taylor.Gd X 0 x Z k γ [(e', Y')] =
      (1 / 2 : ℝ) * Kq e e' * chiE e' x * inner ℝ Y (Lib.SUChart.br Y' Z) := by
  have h1 : ∀ k, ∑ γ : LieIdx N,
      (∑' p, Lib.Taylor.dD (Lib.Taylor.tTerm W X 0 p) 0 [(e, Y), (k, lieBasis N γ)]) * Lib.Taylor.Gd X 0 x Z k γ [(e', Y')] =
      if k = e' then (1 / 2 : ℝ) * Kq e k * chiE k x * inner ℝ Y (Lib.SUChart.br Y' Z) else 0 := by
    intro k
    simp only [hessian_eq, hK, Lib.Taylor.Gd_one, endsZ_add, br_smul, inner_smul_right]
    split_ifs with hk
    · rw [← (lieBasis N).sum_inner_mul_inner Y (Lib.SUChart.br Y' Z), Finset.mul_sum]
      exact Finset.sum_congr rfl fun γ _ => by ring
    · simp
  rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [chiE_off h]; ring

/-- **The gauge identity of `Φ'''` at the flat field.** -/
theorem flat_ward (hD : _root_.YMFlow.DerivNorm.Stmt N) (W : LocalTerms N c Cj) (X : Lie N) (Kq : Kern)
    (hK : ∀ e e' Y Y', W.hessian e e' Y Y' = Kq e e' * inner ℝ Y Y') (hsym : Kq.IsSymm) (x : Pt ℤ)
    (e₁ e₂ : Link ℤ) (Y : Fin 3 → Lie N) :
    ∑ i : Dir, (Phi3 W X 0 ![(x - unit i, i), e₁, e₂] Y - Phi3 W X 0 ![(x, i), e₁, e₂] Y) =
      (1 / 2 : ℝ) * cfrak (Y 0) (Y 1) (Y 2) * Kq e₁ e₂ * (chiE e₁ x - chiE e₂ x) := by
  have h := Lib.Taylor.stat_fun W X 0 (flat_stationary hD W X) x (Y 0) (e₁, Y 1) (e₂, Y 2)
  simp only [Finset.sum_add_distrib] at h
  rw [stat_second W X Kq hK x (Y 0) e₁ e₂ (Y 1) (Y 2), stat_second W X Kq hK x (Y 0) e₂ e₁ (Y 2) (Y 1),
    Lib.SUChart.inner_br_cycl, Lib.SUChart.inner_br_cycl, Lib.SUChart.cfrak_swap (Y 0) (Y 1) (Y 2), hsym e₂ e₁] at h
  have h3 : ∀ k, Phi3 W X 0 ![k, e₁, e₂] Y = vertM W X 0 ![e₁, e₂, k] ![Y 1, Y 2, Y 0] := by
    intro k
    rw [← Phi3_zero_t, ← Phi3_perm W X 0 (finRotate 3) ![k, e₁, e₂] Y]
    congr 1
    · funext m; fin_cases m <;> rfl
    · funext m; fin_cases m <;> rfl
  have h1 : ∀ k, ∑ γ : LieIdx N, (∑' p, Lib.Taylor.dD (Lib.Taylor.tTerm W X 0 p) 0 [(e₁, Y 1), (e₂, Y 2), (k, lieBasis N γ)]) *
      Lib.Taylor.Gd X 0 x (Y 0) k γ [] = Phi3 W X 0 ![k, e₁, e₂] Y *
        ((if k.tgt = x then 1 else 0) - (if k.1 = x then 1 else 0)) := by
    intro k
    have e1 : ∀ γ : LieIdx N, ∑' p, Lib.Taylor.dD (Lib.Taylor.tTerm W X 0 p) 0 [(e₁, Y 1), (e₂, Y 2), (k, lieBasis N γ)] =
        vertM W X 0 ![e₁, e₂, k] ![Y 1, Y 2, lieBasis N γ] := by
      intro γ
      rw [vertM_apply]
      unfold transDerivW
      refine tsum_congr fun p => ?_
      refine Eq.trans ?_ (Lib.Taylor.dD_ofFn_dirDeriv (Lib.Taylor.tTerm W X 0 p) 0 ![e₁, e₂, k] ![Y 1, Y 2, lieBasis N γ])
      rfl
    simp only [e1, Gd_nil, endsZ_sub, inner_smul_right]
    rw [h3, ← vertM_last, Finset.sum_mul]
    exact Finset.sum_congr rfl fun γ _ => by ring
  rw [Finset.sum_congr rfl fun k _ => h1 k, sum_linksAt] at h
  linear_combination h

end YMFlow.M3.Proofs.Vertex
