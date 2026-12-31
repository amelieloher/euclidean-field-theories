module

public import YMFlow.M2.Proofs.CritCoeff.Lat.Fix
public import YMFlow.Lib.Critical.Critical01
public import YMFlow.Lib.Critical.Critical02
public import YMFlow.Lib.Critical.Critical03
import YMFlow.Lib.Critical.Critical05
public import YMFlow.Lib.Critical.Critical06
import YMFlow.Lib.OneStep.OneStep01
import YMFlow.Lib.Resolvent.Resolvent05
import YMFlow.Lib.Series.Series01
import YMFlow.Lib.Taylor.Taylor02
public import YMFlow.Lib.Taylor.Taylor10

/-!
# Locality of the gradient and of the second derivative

A term reads a field only through `rdn`, the norm of what it reads. If a field is at most `m e^{l d(e₀,·)}` (`Prof`), the
derivative of the gradient in this direction, and the change of the second derivative, are at most `C m e^{l d(e₀,·)}`, for
`l ≤ c/4`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology
open Filter

namespace YMFlow.M2.Proofs.CritCoeff

/-- The second derivative of a function of `Pr z`. -/
theorem D2_fac {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P] {τ : E → ℝ}
    {φ : P → ℝ} {Pr : E →L[ℝ] P} (hτ : τ = φ ∘ Pr) {z : E} (hφ : ContDiffAt ℝ 3 φ (Pr z)) (v w : E) :
    fderiv ℝ (fun y => fderiv ℝ τ y w) z v = iteratedFDeriv ℝ 2 φ (Pr z) ![Pr v, Pr w] := by
  have h3 : ContDiffAt ℝ 3 τ z := by rw [hτ]; exact hφ.comp z Pr.contDiff.contDiffAt
  have hd : DifferentiableAt ℝ (fderiv ℝ τ) z :=
    (h3.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  have h1 : fderiv ℝ (fun y => fderiv ℝ τ y w) z v = iteratedFDeriv ℝ 2 τ z ![v, w] := by
    rw [iteratedFDeriv_two_apply, fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [h1, hτ, Lib.Taylor.iteratedFDeriv_comp_clm_at (n := 3) Pr hφ (by norm_num),
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext i; fin_cases i <;> rfl

theorem abs_mul2_le {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (m : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => P) ℝ) {b : ℝ} (hb : ‖m‖ ≤ b) (v w : P) :
    |m ![v, w]| ≤ b * ‖v‖ * ‖w‖ := by
  have h := m.le_opNorm ![v, w]
  rw [Fin.prod_univ_two, Real.norm_eq_abs] at h
  refine h.trans ?_
  rw [← mul_assoc]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  gcongr

theorem iter2_lip {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {φ : P → ℝ} {ρ b : ℝ}
    (hφ : ∀ w ∈ Metric.ball (0 : P) ρ, ContDiffAt ℝ 3 φ w ∧ ‖iteratedFDeriv ℝ 3 φ w‖ ≤ b) {x y : P}
    (hx : x ∈ Metric.ball 0 ρ) (hy : y ∈ Metric.ball 0 ρ) :
    ‖iteratedFDeriv ℝ 2 φ x - iteratedFDeriv ℝ 2 φ y‖ ≤ b * ‖x - y‖ := by
  refine (convex_ball (0 : P) ρ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := iteratedFDeriv ℝ 2 φ)
    (fun w hw => ((hφ w hw).1.differentiableAt_iteratedFDeriv (by norm_num))) (fun w hw => ?_) hy hx
  rw [norm_fderiv_iteratedFDeriv]; exact (hφ w hw).2

theorem LocalFam.Good.D2_ιe_off {V 𝔏 Y : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [DecidableEq 𝔏]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {T : Lib.Critical.LocalFam 𝔏 Y V} {ρ : ℝ} (hT : T.Good ρ) (t : T.J) {z : Lib.Critical.FZ 𝔏 Y V}
    (hz : z ∈ Metric.ball 0 ρ) {e e' : 𝔏} (h : e ∉ T.S t ∨ e' ∉ T.S t) (X X' : V) :
    T.D2 t z (Lib.Critical.ιe Y e' X') (Lib.Critical.ιe Y e X) = 0 := by
  rcases h with h | h
  · exact hT.D2_off_right t hz _ (by rw [Lib.Critical.ιe_apply]) (Lib.Critical.LocalFam.off_of_not_mem h X)
  · exact hT.D2_off_left t hz (by rw [Lib.Critical.ιe_apply]) (Lib.Critical.LocalFam.off_of_not_mem h X') _

/-- A product of bounds. -/
theorem mul4_le {b x x' y y' w w' : ℝ} (hb : 0 ≤ b) (hx : x ≤ x') (hy : y ≤ y') (hw : w ≤ w') (h0 : 0 ≤ x)
    (hy0 : 0 ≤ y) (hw0 : 0 ≤ w) : b * x * y * w ≤ b * x' * y' * w' := by
  have := h0.trans hx
  have := hy0.trans hy
  gcongr

variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {R Rc : Type} [CommRing R] [CommRing Rc] [DecidableEq R] {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {W : LocalTerms N c Cj} {h : Lib.Critical.SUFacts N c₁} {D : Lib.Critical.JetC K h} {L : Lib.Critical.Lat R Rc}

/-- A link of the block of `q`. -/
def lk1 : Link ℤ := ((0 : Pt ℤ), (0 : Dir))

theorem lk1_mem (K : Construction N ε) : lk1 ∈ Lib.Taylor.XB K :=
  Lib.Taylor.mem_ballLinks_of_ldist (i := (0 : Dir)) (by simp [lk1, ldist, pdist, CoordAbs.cabs])

/-- What a term reads. -/
def rdn (K : Construction N ε) (L : Lib.Critical.Lat R Rc) (t : (Pt R × Finset (Link ℤ)) ⊕ Link Rc) (z : L.ZP N) : ℝ :=
  Sum.elim (fun p : Pt R × Finset (Link ℤ) => ‖L.prS p.2 (L.rdW p.1) z‖) (fun f : Link Rc => ‖L.prQ (Lib.Taylor.XB K) f z‖) t

omit [DecidableEq R] in
theorem rdn_nonneg (t) (z : L.ZP N) : 0 ≤ rdn K L t z := by rcases t with p | f <;> exact norm_nonneg _

omit [DecidableEq R] in
theorem rdn_le (t) (z : L.ZP N) : rdn K L t z ≤ ‖z‖ := by
  rcases t with p | f
  · exact L.norm_prS_apply_le _ _ z
  · exact L.norm_prQ_apply_le _ _ z

omit [DecidableEq R] in
/-- The second derivatives of a term through what it reads. -/
theorem lat_D2 (t : (Lib.Critical.latFam K W D.KJ D.CQ L).J) {z z' : L.ZP N} (hz : z ∈ Metric.ball 0 D.ρ)
    (hz' : z' ∈ Metric.ball 0 D.ρ) (v w : L.ZP N) :
    |(Lib.Critical.latFam K W D.KJ D.CQ L).D2 t z v w| ≤ (Lib.Critical.latFam K W D.KJ D.CQ L).b t 2 * rdn K L t v * rdn K L t w ∧
    |(Lib.Critical.latFam K W D.KJ D.CQ L).D2 t z v w - (Lib.Critical.latFam K W D.KJ D.CQ L).D2 t z' v w| ≤
      (Lib.Critical.latFam K W D.KJ D.CQ L).b t 3 * rdn K L t (z - z') * rdn K L t v * rdn K L t w := by
  have gen : ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {φ : P → ℝ} {Pr : L.ZP N →L[ℝ] P} {τ : L.ZP N → ℝ}
      {b : ℕ → ℝ}, τ = φ ∘ Pr → (∀ z, ‖Pr z‖ ≤ ‖z‖) → (∀ w ∈ Metric.ball (0 : P) D.ρ, ∀ k : ℕ, ContDiffAt ℝ k φ w ∧
        ‖iteratedFDeriv ℝ k φ w‖ ≤ b k) →
      |fderiv ℝ (fun y => fderiv ℝ τ y w) z v| ≤ b 2 * ‖Pr v‖ * ‖Pr w‖ ∧
      |fderiv ℝ (fun y => fderiv ℝ τ y w) z v - fderiv ℝ (fun y => fderiv ℝ τ y w) z' v| ≤
        b 3 * ‖Pr (z - z')‖ * ‖Pr v‖ * ‖Pr w‖ := by
    intro P _ _ φ Pr τ b hτ hPr hφ
    have hin : ∀ {z}, z ∈ Metric.ball (0 : L.ZP N) D.ρ → Pr z ∈ Metric.ball (0 : P) D.ρ := fun {z} hz => by
      rw [mem_ball_zero_iff] at hz ⊢; exact (hPr z).trans_lt hz
    rw [D2_fac hτ (hφ _ (hin hz) 3).1, D2_fac hτ (hφ _ (hin hz') 3).1]
    refine ⟨abs_mul2_le _ (hφ _ (hin hz) 2).2 _ _, ?_⟩
    have h1 := iter2_lip (b := b 3) (fun w hw => hφ w hw 3) (hin hz) (hin hz')
    rw [← map_sub] at h1
    exact abs_mul2_le (iteratedFDeriv ℝ 2 φ (Pr z) - iteratedFDeriv ℝ 2 φ (Pr z')) h1 _ _
  rcases t with p | f
  · refine gen (Lib.Critical.latFam_τ_inl (K := K) (W := W) p) (fun z => L.norm_prS_apply_le _ _ z)
      (b := Lib.Critical.bW W D.KJ p.2) fun w hw k => ?_
    have h1 : ‖w‖ ≤ c₁ / 8 := (mem_ball_zero_iff.1 hw).le.trans D.ρ_le
    obtain ⟨h2, h3⟩ := Lib.Critical.FW_jets h D.KJ_nonneg D.hKJ (W.smooth p.2) h1 k
    exact ⟨h2, h3 _ fun m hm => Lib.Taylor.norm_derivX_le_cNorm_PerRule (Lib.OneStep.cNorm_ne_top W p.2 k) _ hm⟩
  · refine gen (Lib.Critical.latFam_τ_inr (K := K) (W := W) f) (fun z => L.norm_prQ_apply_le _ _ z) (b := D.CQ) fun w hw k => ?_
    obtain ⟨h2, h3⟩ := D.hCQ f.2 w (mem_ball_zero_iff.1 hw).le
    exact ⟨h2.of_le (by exact_mod_cast le_top), h3 k⟩

/-- The triple is at most `m e^{l d(e₀,·)}`. -/
structure Prof (L : Lib.Critical.Lat R Rc) (l m : ℝ) (e₀ : Link R) (z : L.ZP N) : Prop where
  a : ∀ e : L.Fr, ‖z.1 e‖ ≤ m * Real.exp (l * L.d e₀ e.1)
  b : ∀ e : L.Fr, ‖z.2.1 e‖ ≤ m * Real.exp (l * L.d e₀ e.1)
  c : ∀ f, ‖z.2.2 f‖ ≤ m * Real.exp (l * L.d e₀ (L.rdQ f lk1))

/-- The constant of the block. -/
def cEq (K : Construction N ε) (c : ℝ) : ℝ := Real.exp (c / 4 * dOrigin (Lib.Taylor.XB K))

theorem cEq_pos (K : Construction N ε) (c : ℝ) : 0 < cEq K c := Real.exp_pos _

omit [DecidableEq R] in
/-- **The weight of a term.** -/
theorem rdn_prof (W : LocalTerms N c Cj) {KJ CQ : ℕ → ℝ} {l m : ℝ} (hm : 0 ≤ m) (hl : 0 ≤ l) (hlc : l ≤ c / 4) {e₀ : Link R}
    {z : L.ZP N} (hz : Prof L l m e₀ z) (t : (Lib.Critical.latFam K W KJ CQ L).J) {e e' : L.Fr}
    (he : e ∈ (Lib.Critical.latFam K W KJ CQ L).S t) (he' : e' ∈ (Lib.Critical.latFam K W KJ CQ L).S t) :
    rdn K L t z ≤ m * cEq K c * Real.exp (l * L.d e₀ e.1) * Real.exp (-(l * L.dF e e')) *
      ∑ e₂ ∈ (Lib.Critical.latFam K W KJ CQ L).S t, Real.exp (c / 2 * L.dF e e₂) := by
  have hc := W.c_pos
  set X := m * cEq K c * Real.exp (l * L.d e₀ e.1) * Real.exp (-(l * L.dF e e')) *
      ∑ e₂ ∈ (Lib.Critical.latFam K W KJ CQ L).S t, Real.exp (c / 2 * L.dF e e₂)
  have hX : 0 ≤ X := by
    have := cEq_pos K c
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  have key : ∀ (g : Link R) (e₂ : L.Fr), e₂ ∈ (Lib.Critical.latFam K W KJ CQ L).S t →
      L.d e₀ g ≤ L.d e₀ e.1 + dOrigin (Lib.Taylor.XB K) + L.dF e e₂ → m * Real.exp (l * L.d e₀ g) ≤ X := by
    intro g e₂ h2 hg
    have hs : ∀ e₃ ∈ (Lib.Critical.latFam K W KJ CQ L).S t, Real.exp (c / 2 * L.dF e e₃) ≤
        ∑ e₂ ∈ (Lib.Critical.latFam K W KJ CQ L).S t, Real.exp (c / 2 * L.dF e e₂) := fun e₃ h3 =>
      Finset.single_le_sum (f := fun e₂ => Real.exp (c / 2 * L.dF e e₂)) (fun _ _ => (Real.exp_pos _).le) h3
    have hd1 := L.pdF.nonneg e e'
    have hd2 := L.pdF.nonneg e e₂
    have h5 : Real.exp (l * L.dF e e' + l * L.dF e e₂) ≤
        ∑ e₂ ∈ (Lib.Critical.latFam K W KJ CQ L).S t, Real.exp (c / 2 * L.dF e e₂) := by
      rcases le_total (L.dF e e') (L.dF e e₂) with h6 | h6
      · refine le_trans (Real.exp_le_exp.2 ?_) (hs e₂ h2); nlinarith
      · refine le_trans (Real.exp_le_exp.2 ?_) (hs e' he'); nlinarith
    have hO : (0 : ℝ) ≤ dOrigin (Lib.Taylor.XB K) := Nat.cast_nonneg _
    calc m * Real.exp (l * L.d e₀ g)
        ≤ m * Real.exp (c / 4 * dOrigin (Lib.Taylor.XB K) + l * L.d e₀ e.1 + -(l * L.dF e e') +
            (l * L.dF e e' + l * L.dF e e₂)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hm
          have := mul_le_mul_of_nonneg_left hg hl
          nlinarith [mul_le_mul_of_nonneg_right hlc hO]
      _ = m * cEq K c * Real.exp (l * L.d e₀ e.1) * Real.exp (-(l * L.dF e e')) *
            Real.exp (l * L.dF e e' + l * L.dF e e₂) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_add]; unfold cEq; ring
      _ ≤ X := by
          have := cEq_pos K c
          exact mul_le_mul_of_nonneg_left h5 (by positivity)
  have hO : (0 : ℝ) ≤ dOrigin (Lib.Taylor.XB K) := Nat.cast_nonneg _
  have hfield : ∀ (A : Lib.Critical.FE L.Fr (Lie N)), (∀ e : L.Fr, ‖A e‖ ≤ m * Real.exp (l * L.d e₀ e.1)) → ∀ g : Link R,
      (∀ hg : ¬ L.tree g, (⟨g, hg⟩ : L.Fr) ∈ (Lib.Critical.latFam K W KJ CQ L).S t) → ‖L.extF (⇑A) g‖ ≤ X := by
    intro A hA g hg
    by_cases ht : L.tree g
    · rw [L.extF_tree _ ht, norm_zero]; exact hX
    · rw [L.extF_free _ ⟨g, ht⟩]
      refine (hA ⟨g, ht⟩).trans (key g ⟨g, ht⟩ (hg ht) ?_)
      have := L.pd.tri e₀ e.1 g
      change L.d e₀ g ≤ L.d e₀ e.1 + dOrigin (Lib.Taylor.XB K) + L.d e.1 g
      linarith
  have hS : ∀ {S : Finset (Link ℤ)} {rd : Link ℤ → Link R}, (∀ e₁ ∈ S, ∀ hg : ¬ L.tree (rd e₁),
      (⟨rd e₁, hg⟩ : L.Fr) ∈ (Lib.Critical.latFam K W KJ CQ L).S t) → ‖L.prS S rd z‖ ≤ X := fun {S rd} hg => by
    rw [L.prS_apply, Prod.norm_mk]
    exact max_le ((pi_norm_le_iff_of_nonneg hX).2 fun e₁ => hfield z.1 hz.a _ (hg e₁.1 e₁.2))
      ((pi_norm_le_iff_of_nonneg hX).2 fun e₁ => hfield z.2.1 hz.b _ (hg e₁.1 e₁.2))
  rcases t with p | f
  · exact hS fun e₁ h1 hg => L.mem_frS.2 ⟨e₁, h1, rfl⟩
  · change ‖L.prQ (Lib.Taylor.XB K) f z‖ ≤ X
    rw [L.prQ_apply, Prod.norm_mk]
    refine max_le (hS fun e₁ h1 hg => L.mem_frS.2 ⟨e₁, h1, rfl⟩) ((hz.c f).trans ?_)
    obtain ⟨e₂, h2, h3⟩ := L.mem_frS.1 he
    refine key _ e he ?_
    have t1 := L.pd.tri e₀ e.1 (L.rdQ f lk1)
    have t2 := L.lipQ f e₂ lk1
    have t3 : (ldist e₂ lk1 : ℝ) ≤ dOrigin (Lib.Taylor.XB K) := by exact_mod_cast Lib.Critical.ldist_le_dOrigin h2 (lk1_mem K)
    rw [← h3] at t1 ⊢
    have t4 := L.pdF.nonneg e e
    linarith

/-- **The second derivative depends locally on the field.** -/
theorem hk_local {l m : ℝ} (hm : 0 ≤ m) (hl : 0 ≤ l) (hlc : l ≤ c / 4) {e₀ : Link R} {z z' : L.ZP N}
    (hz : z ∈ Metric.ball 0 D.ρ) (hz' : z' ∈ Metric.ball 0 D.ρ) (hp : Prof L l m e₀ (z - z')) (e e' : L.Fr) :
    ‖(Lib.Critical.latFam K W D.KJ D.CQ L).hk z e e' - (Lib.Critical.latFam K W D.KJ D.CQ L).hk z' e e'‖ ≤
      m * cEq K c * Lib.Critical.decM K W D.KJ D.CQ 3 * Real.exp (l * L.d e₀ e.1) * Real.exp (-(l * L.dF e e')) := by
  set T := Lib.Critical.latFam K W D.KJ D.CQ L
  have hT : T.Good D.ρ := Lib.Critical.latFam_good K W D L
  have hD := Lib.Critical.latFam_decay K W D L
  obtain ⟨w1, w2⟩ := Lib.Critical.latFam_weight W D.KJ_nonneg D.CQ_nonneg L 3 e
  have hE := cEq_pos K c
  have hM := Lib.Critical.decM_nonneg K W D.KJ_nonneg D.CQ_nonneg 3
  set B := m * cEq K c * Real.exp (l * L.d e₀ e.1) * Real.exp (-(l * L.dF e e'))
  have hB : 0 ≤ B := by positivity
  refine Lib.Critical.norm_le_of_inner_le _ (by positivity) fun X Y => ?_
  have hb : ∀ t, |T.D2 t z (Lib.Critical.ιe (L.YP N) e' Y) (Lib.Critical.ιe (L.YP N) e X) - T.D2 t z' (Lib.Critical.ιe (L.YP N) e' Y) (Lib.Critical.ιe (L.YP N) e X)| ≤
      (T.bAt e 3 t * ∑ e₂ ∈ T.S t, Real.exp (c / 2 * L.dF e e₂)) * (B * (‖X‖ * ‖Y‖)) := fun t => by
    have hs : 0 ≤ ∑ e₂ ∈ T.S t, Real.exp (c / 2 * L.dF e e₂) := Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
    have h0 : 0 ≤ (T.bAt e 3 t * ∑ e₂ ∈ T.S t, Real.exp (c / 2 * L.dF e e₂)) * (B * (‖X‖ * ‖Y‖)) :=
      mul_nonneg (mul_nonneg (Lib.Critical.LocalFam.bAt_nonneg hT e 3 t) hs) (by positivity)
    by_cases he : e ∈ T.S t ∧ e' ∈ T.S t
    · obtain ⟨he, he'⟩ := he
      have h1 := (lat_D2 (W := W) t hz hz' (Lib.Critical.ιe (L.YP N) e' Y) (Lib.Critical.ιe (L.YP N) e X)).2
      have h2 := rdn_prof W hm hl hlc hp t he he'
      have h3 := rdn_le (K := K) t (Lib.Critical.ιe (L.YP N) e' Y)
      have h4 := rdn_le (K := K) t (Lib.Critical.ιe (L.YP N) e X)
      rw [Lib.Critical.LocalFam.norm_ιe_apply] at h3 h4
      rw [Lib.Critical.LocalFam.bAt, if_pos he]
      refine h1.trans ((mul4_le (hT.b_nonneg t 3) h2 h3 h4 (rdn_nonneg t _) (rdn_nonneg t _)
        (rdn_nonneg t _)).trans (le_of_eq ?_))
      simp only [B, T]; ring
    · have he2 : e ∉ T.S t ∨ e' ∉ T.S t := by tauto
      rw [(YMFlow.M2.Proofs.CritCoeff.LocalFam.Good.D2_ιe_off hT) t hz he2, (YMFlow.M2.Proofs.CritCoeff.LocalFam.Good.D2_ιe_off hT) t hz' he2, sub_zero, abs_zero]
      exact h0
  have hsb := w1.mul_right (B * (‖X‖ * ‖Y‖))
  have hsa := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hb hsb
  rw [show (T.hk z e e' - T.hk z' e e') Y = T.hk z e e' Y - T.hk z' e e' Y from rfl, inner_sub_left, hT.inner_hk hz,
    hT.inner_hk hz', ← (hT.summable_D2_ιe hD hz e e' X Y).tsum_sub (hT.summable_D2_ιe hD hz' e e' X Y)]
  refine (Lib.Series.abs_tsum_le hsa).trans ((hsa.tsum_le_tsum hb hsb).trans ?_)
  rw [tsum_mul_right]
  calc _ ≤ Lib.Critical.decM K W D.KJ D.CQ 3 * (B * (‖X‖ * ‖Y‖)) := mul_le_mul_of_nonneg_right w2 (by positivity)
    _ = _ := by simp only [B]; ring

/-- **The derivative of the gradient in a direction with a profile.** -/
theorem dgrad_local {l m : ℝ} (hm : 0 ≤ m) (hl : 0 ≤ l) (hlc : l ≤ c / 4) {e₀ : Link R} {z v : L.ZP N}
    (hz : z ∈ Metric.ball 0 D.ρ) (hp : Prof L l m e₀ v) (e : L.Fr) (X : Lie N) :
    |inner ℝ ((fderiv ℝ (Lib.Critical.latFam K W D.KJ D.CQ L).grad z v) e) X| ≤
      m * cEq K c * Lib.Critical.decM K W D.KJ D.CQ 2 * Real.exp (l * L.d e₀ e.1) * ‖X‖ := by
  set T := Lib.Critical.latFam K W D.KJ D.CQ L
  have hT : T.Good D.ρ := Lib.Critical.latFam_good K W D L
  obtain ⟨w1, w2⟩ := Lib.Critical.latFam_weight W D.KJ_nonneg D.CQ_nonneg L 2 e
  have hE := cEq_pos K c
  set B := m * cEq K c * Real.exp (l * L.d e₀ e.1)
  have hB : 0 ≤ B := by positivity
  rw [hT.inner_fderiv_grad hz]
  have hb : ∀ t, |T.D2 t z v (Lib.Critical.ιe (L.YP N) e X)| ≤
      (T.bAt e 2 t * ∑ e₂ ∈ T.S t, Real.exp (c / 2 * L.dF e e₂)) * (B * ‖X‖) := fun t => by
    have hs : 0 ≤ ∑ e₂ ∈ T.S t, Real.exp (c / 2 * L.dF e e₂) := Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
    by_cases he : e ∈ T.S t
    · have h1 := (lat_D2 (W := W) t hz hz v (Lib.Critical.ιe (L.YP N) e X)).1
      have h2 := rdn_prof W hm hl hlc hp t he he
      rw [L.pdF.self, mul_zero, neg_zero, Real.exp_zero, mul_one] at h2
      have h4 := rdn_le (K := K) t (Lib.Critical.ιe (L.YP N) e X)
      rw [Lib.Critical.LocalFam.norm_ιe_apply] at h4
      rw [Lib.Critical.LocalFam.bAt, if_pos he]
      have hb0 := hT.b_nonneg t 2
      calc _ ≤ T.b t 2 * rdn K L t v * rdn K L t (Lib.Critical.ιe (L.YP N) e X) := h1
        _ ≤ T.b t 2 * (B * ∑ e₂ ∈ T.S t, Real.exp (c / 2 * L.dF e e₂)) * ‖X‖ := by
            have := rdn_nonneg (K := K) t (Lib.Critical.ιe (L.YP N) e X)
            gcongr
        _ = _ := by ring
    · rw [hT.D2_off_right t hz _ (by rw [Lib.Critical.ιe_apply]) (Lib.Critical.LocalFam.off_of_not_mem he X), abs_zero]
      exact mul_nonneg (mul_nonneg (Lib.Critical.LocalFam.bAt_nonneg hT e 2 t) hs) (by positivity)
  have hsb := w1.mul_right (B * ‖X‖)
  have hsa := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hb hsb
  refine (Lib.Series.abs_tsum_le hsa).trans ((hsa.tsum_le_tsum hb hsb).trans ?_)
  rw [tsum_mul_right]
  calc _ ≤ Lib.Critical.decM K W D.KJ D.CQ 2 * (B * ‖X‖) := mul_le_mul_of_nonneg_right w2 (by positivity)
    _ = _ := by simp only [B]; ring

end YMFlow.M2.Proofs.CritCoeff
