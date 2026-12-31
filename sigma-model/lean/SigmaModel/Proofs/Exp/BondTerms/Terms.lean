module

public import SigmaModel.Proofs.Exp.BondTerms.Bond
public import SigmaModel.Statements.Exp.Assembly

/-!
# TermsSmall (L1352–L1355, L1407–L1416)
Sum the separate bond bounds and use the defect estimate at a plaquette.
-/

public section

namespace SigmaModel

namespace BondTerms

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']

@[expose] noncomputable def budget (X : StepOn 𝕜 n G G') (m : ℕ) (K : ℝ) : ℝ :=
  K * X.big ^ m * (X.u ^ 4 + Real.exp (-(X.M : ℝ) / K))

private theorem budget_nonneg (X : StepOn 𝕜 n G G') {m : ℕ} {K : ℝ}
    (hK : 0 ≤ K) (hX : X.toStepData.IsNormal) : 0 ≤ budget X m K := by
  unfold budget
  have hbig := hX.big
  positivity

theorem aggregate_bond (X : StepOn 𝕜 n G G') (s : StepState n G G')
    (f : X.T'.bondsIn s.B) {a : ℝ} (ha : 0 ≤ a)
    (h : ¬ X.Near s.m 5 (X.g.coarsePlace (X.T'.lift f.1.1, f.1.2)) →
      JetAt 8 X.u' (fun V => (X.quad s.B s.q V).U f) s.V a ∧
      JetAt 8 X.u' (fun V => (X.quad s.B s.q V).Z f) s.V a ∧
      ∀ i, JetAt 8 X.u' (fun V => (X.quad s.B s.q V).N (Sum.inl (i, f))) s.V a) :
    JetAt 8 X.u' (fun V => X.bondFar {s with V := V} f) s.V (4 * a) := by
  classical
  by_cases hn : X.Near s.m 5 (X.g.coarsePlace (X.T'.lift f.1.1, f.1.2))
  · have he : (fun V => X.bondFar {s with V := V} f) = fun _ => 0 := by
      funext V
      simp [StepOn.bondFar, StepOn.beyond, hn]
    rw [he]
    exact jet_mono jet_zero (by positivity)
  · have he : (fun V => X.bondFar {s with V := V} f) =
        fun V => (X.quad s.B s.q V).U f + (X.quad s.B s.q V).Z f +
          ∑ i, (X.quad s.B s.q V).N (Sum.inl (i, f)) := by
      funext V
      simp [StepOn.bondFar, StepOn.beyond, hn]
    rw [he]
    obtain ⟨hU, hZ, hN⟩ := h hn
    have hj := jet_add (jet_add hU hZ) (jet_sum Finset.univ _ (fun _ : Fin 2 => a)
      (fun i _ => hN i))
    convert hj using 1
    simp
    ring

theorem aggregate_scale (X : StepOn 𝕜 n G G') (m : ℕ) {K₁ K : ℝ}
    (hX : X.toStepData.IsNormal) (hK₁ : 1 ≤ K₁) (hK : 4 * K₁ ≤ K) :
    4 * budget X m K₁ ≤ budget X m K := by
  have hK₁' : 0 < K₁ := by linarith
  have hK' : 0 < K := by linarith
  have hbig : 0 ≤ X.big := by linarith [hX.big]
  have hE : Real.exp (-(X.M : ℝ) / K₁) ≤ Real.exp (-(X.M : ℝ) / K) := by
    apply Real.exp_le_exp.mpr
    rw [div_le_div_iff₀ hK₁' hK']
    exact mul_le_mul_of_nonpos_left (by linarith) (neg_nonpos.mpr (Nat.cast_nonneg _))
  unfold budget
  calc
    _ = (4 * K₁) * X.big ^ m * (X.u ^ 4 + Real.exp (-(X.M : ℝ) / K₁)) := by ring
    _ ≤ _ := by gcongr

theorem plaquette_bound (X : StepOn 𝕜 n G G') (s : StepState n G G') (o : G')
    (Y : X.T'.plaquettesIn s.B) {m : ℕ} {K c b : ℝ} {ε : EdgeCoef}
    (hX : X.toStepData.IsNormal) (hg : X.g.IsLawful) (hc : 0 < c) (hb : 0 ≤ b)
    (hO : X.O.IsBounded X.g c b) (hex : X.O.IsExact unitStep unitStep X.S.c₀)
    (hR : X.O.root' = edgeKer ε) (hInv : X.O.IsCovariant X.g)
    (hM : 10 * (X.g.side : ℝ) ≤ X.M) (hu : 0 < X.u') (hu' : 8 * X.u' ≤ 1)
    (hK : 1 ≤ K) (hK' : 1000000 * (X.g.side : ℝ) / c ≤ K)
    (hK'' : 8000000 * (b * (4 * b + 4) * Real.exp (3 * c)) ^ 2 ≤ K)
    (hc₀ : X.S.c₀ ≤ 1) (hB : wide X.g X.T' X.M 1 {o} ⊆ s.B)
    (ho : cornerWeight X.T' Y.val o ≠ 0) :
    JetAt 8 X.u' (fun V => X.plaquetteFar {s with V := V} Y) s.V (budget X m K) := by
  classical
  by_cases hn : X.Near s.m 5 (X.g.plaquettePlace (X.T'.lift Y.val))
  · have he : (fun V => X.plaquetteFar {s with V := V} Y) = fun _ => 0 := by
      funext V
      simp [StepOn.plaquetteFar, StepOn.beyond, hn]
    rw [he]
    exact jet_mono jet_zero (budget_nonneg X (by linarith) hX)
  · have he : (fun V => X.plaquetteFar {s with V := V} Y) =
        fun V => (X.quad s.B s.q V).N (Sum.inr Y) := by
      funext V
      simp [StepOn.plaquetteFar, StepOn.beyond, hn]
    rw [he]
    apply jet_mono (defect_jet X s.B hg hc.le hb hO hex hR hInv hM hu hu' s.q s.V
      (Sum.inr Y) o (plaquette_anchor X s.B Y o ho) hB)
    refine (defect_budget_le X hc hb hK (Nat.succ_le_of_lt hg.side_pos) hK' hc₀).trans ?_
    unfold budget
    have hbig : 1 ≤ X.big := hX.big
    calc
      _ ≤ K * Real.exp (-(X.M : ℝ) / K) :=
        mul_le_mul_of_nonneg_right hK'' (Real.exp_pos _).le
      _ ≤ _ := by
        have hP : 1 ≤ X.big ^ m := one_le_pow₀ hbig
        calc
          _ ≤ K * X.big ^ m * Real.exp (-(X.M : ℝ) / K) :=
            mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by linarith) hP)
              (Real.exp_pos _).le
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity))
            (mul_nonneg (by linarith) (by positivity))

end BondTerms

open BondTerms

/-- L1352–L1355: the separate bond estimates and the plaquette defect bound. -/
private theorem terms_of_bond (hBond : BondTermsSmall.Stmt) (hLarge : LargeStep.Stmt) :
    TermsSmall.Stmt := by
  intro n Cl hn hCl
  obtain ⟨m, L₀, P₀, hBond⟩ := hBond n Cl hn hCl
  obtain ⟨P₁, hLarge⟩ := hLarge n 1 Cl hn
  refine ⟨m, max L₀ 2, max P₀ P₁, fun L hL σ a => ?_⟩
  have hL₀ := (le_max_left L₀ 2).trans hL
  have hL₂ := (le_max_right L₀ 2).trans hL
  obtain ⟨W₀, hW₀, hBond⟩ := hBond L hL₀ σ a
  refine ⟨W₀, hW₀, fun W hW => ?_⟩
  obtain ⟨K₀, hK₀, hBond⟩ := hBond W hW
  refine ⟨K₀, hK₀, fun Kc hKc => ?_⟩
  obtain ⟨K₁, hK₁, hBond⟩ := hBond Kc hKc
  let C := 8000000 * (Cl.B * (4 * Cl.B + 4) * Real.exp (3 * Cl.c)) ^ 2
  let K := max (4 * K₁) (max 32 (max (50 * L) (max (1000000 * (5 * L) / Cl.c) C)))
  have hKK₁ : 4 * K₁ ≤ K := le_max_left _ _
  have hK32 : 32 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK50 : 50 * L ≤ K :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hKrate : 1000000 * (5 * L) / Cl.c ≤ K :=
    (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  have hKC : C ≤ K := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))
  have hK : 1 ≤ K := by linarith
  refine ⟨K, hK, fun P hP => ?_⟩
  obtain ⟨H₀, hBond⟩ := hBond P ((le_max_left _ _).trans hP)
  obtain ⟨H₁, hLarge⟩ := hLarge P ((le_max_right _ _).trans hP) L hL₂ K hK
  refine ⟨max H₀ H₁, fun H hH k hk X₀ hX₀ => ?_⟩
  have hXL := hLarge H ((le_max_right _ _).trans hH) σ a W Kc k hk X₀ hX₀
  have hXB := hBond H ((le_max_left _ _).trans hH) k hk X₀ hX₀
  intro 𝕜 _ G G' _ _ X r δ κ hX hReg
  subst X₀
  have hB := hXB 𝕜 G G' X r δ κ rfl (hReg.mono (by linarith))
  obtain ⟨ε, κ₀, C₀, hS, hOps, _⟩ := hX₀.kernels
  have hc₀ : X.S.c₀ = Cl.c₀ := by rw [hS]; rfl
  have hSide : (X.g.side : ℝ) ≤ 5 * L := by
    have hh : X.g.side ≤ 5 * L := by rcases hX₀.side with h | h <;> omega
    exact_mod_cast hh
  have hM : 10 * (X.g.side : ℝ) ≤ X.M := by
    linarith [hXL.range.1]
  have hKr : 1000000 * (X.g.side : ℝ) / Cl.c ≤ K := by
    exact (div_le_div_of_nonneg_right (by gcongr) hCl.c_pos.le).trans hKrate
  have hu := scale_u' X hK32 hXL
  intro s o U ρ hU hGood hSmall
  constructor
  · intro f hf
    apply jet_mono (aggregate_bond X s f (budget_nonneg X (by linarith : 0 ≤ K₁) hXL.normal) ?_)
      (aggregate_scale X m hXL.normal hK₁ hKK₁)
    intro hnear
    exact (hB s o hU hGood hSmall f hf hnear).2
  · intro Y hY
    exact plaquette_bound X s o Y hXL.normal hOps.grid.lawful hCl.c_pos hCl.B_pos.le hOps.bounded
      (hc₀ ▸ hOps.exact) hOps.step.2.2.2.2 hOps.covariant hM hu.1 hu.2 hK hKr hKC
      (by rw [hc₀]; exact hCl.c₀_lt.le) hU hY

/-- L1352–L1355: the bond and plaquette contributions. -/
theorem TermsSmall.proof_of (hLarge : LargeStep.Stmt) : TermsSmall.Stmt :=
  terms_of_bond (BondTermsSmall.proof_of hLarge) hLarge

end SigmaModel
