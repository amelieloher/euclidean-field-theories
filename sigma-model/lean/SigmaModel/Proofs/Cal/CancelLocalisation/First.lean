module

public import SigmaModel.Proofs.Cal.CancelLocalisation.Line
public import SigmaModel.Proofs.Cal.PinnedKernel.Proof
public import SigmaModel.Proofs.Cal.ResidualAgreement.Stage
public import SigmaModel.Proofs.Stiff.Assembled.Closed.ChainConditional
public import SigmaModel.Proofs.Compact.Profiles.PassProfile

/-! # The derivative of the first localised test

`CalCancelFirstDerivative` (P2:L4904–4912): the derivative of the first localised test is at most
a fixed power of the stiffness, with the exponent chosen before the lag and the patch radius.

The derivative is that of an average of pinned integrals. Along a line of coarse fields the pinned
density, divided by its value at the centres, is a `C¹` function whose integral is differentiated
by integration by parts on the free spins (`Engine.lean`, `Line.lean`). -/

public section

namespace SigmaModel.CalCancelFirstDerivative

open MeasureTheory Set Filter Compact Stiff Cal
open scoped RealInnerProductSpace Topology
open Classical

/-- The three propagation modes are averages over the block with weights of total mass at most
one. -/
theorem exists_mode_weights {l : ℕ} {s : Schedule} (hs : s.Valid) (i : Fin s.J)
    (hg : (s.grid hs true i).Legal) (hL : 10 ≤ (s.grid hs true i).L) {φ : ℝ → ℝ}
    (hφ : IsBump φ) (mode : Option Bool)
    (child : ∀ i : Fin s.J, s.LevelSite true i.succ → s.LevelSite true i.castSucc)
    (hchild : mode = none → ∀ y, (s.grid hs true i).index (child i y) = y)
    (y : (s.grid hs true i).Y) :
    ∃ c : (s.grid hs true i).X → ℝ, (∀ x, 0 ≤ c x) ∧ ∑ x, c x ≤ 1 ∧
      (∀ x, c x ≠ 0 → (s.grid hs true i).index x = y) ∧
      ∀ f : (s.grid hs true i).X → Tensor s.n l,
        (match mode with
          | none => f (child i y)
          | some false => Cal.average s hs true i.castSucc i.succ f y
          | some true => Cal.bumpAverage s hs true φ i.castSucc i.succ f y)
        = ∑ x, c x • f x := by
  let _ := s.levelNeZero hs true i.castSucc
  let _ : NeZero (s.grid hs true i).fine := s.levelNeZero hs true i.castSucc
  rcases mode with _ | (_ | _)
  · obtain ⟨x₀, hx₀⟩ : ∃ x₀ : (s.grid hs true i).X, x₀ = child i y := ⟨_, rfl⟩
    refine ⟨fun x => if x = x₀ then 1 else 0, fun x => ?_, ?_, fun x hx => ?_, fun f => ?_⟩
    · positivity
    · rw [Finset.sum_ite_eq' Finset.univ, ite_eq_left (Finset.mem_univ _)]
    · have h : x = x₀ := by
        by_contra h
        exact hx (ite_eq_right h)
      rw [h, hx₀]
      exact hchild rfl y
    · simp only [ite_smul, one_smul, zero_smul]
      rw [Finset.sum_ite_eq' Finset.univ, ite_eq_left (Finset.mem_univ _), hx₀]
  · set Ds : Finset (s.grid hs true i).X :=
      Cal.descendants s hs true i.castSucc i.succ {y} with hDs
    refine ⟨fun x => if x ∈ Ds then (Ds.card : ℝ)⁻¹ else 0, fun x => ?_, ?_, fun x hx => ?_,
      fun f => ?_⟩
    · positivity
    · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      exact mul_inv_le_one
    · have h : x ∈ Ds := by
        by_contra h
        exact hx (ite_eq_right h)
      exact (CalCancelLocalisation.ancestor_succ i hs x).symm.trans
        (CalCancelLocalisation.ancestor_eq_of_mem (s := s) (hs := hs) i.castSucc i.succ x y h)
    · change (Ds.card : ℝ)⁻¹ • ∑ x ∈ Ds, f x = _
      simp only [ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter]
      rw [Finset.smul_sum]
  · have hw : ∀ x : (s.grid hs true i).X,
        Cal.bumpWeight s hs true φ i.castSucc i.succ y x =
          if (s.grid hs true i).index x = y then (s.grid hs true i).Q φ y x else 0 := by
      intro x
      have hfil : (Finset.univ.filter fun k : Fin s.J =>
          i.castSucc.val ≤ k.val ∧ k.val < i.succ.val) = {i} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]
        omega
      have h1 : Cal.ancestor s true i.castSucc i.succ x = (s.grid hs true i).index x :=
        CalCancelLocalisation.ancestor_succ i hs x
      have h2 : (∏ k ∈ ({i} : Finset (Fin s.J)), (s.grid hs true k).Q φ
          (Cal.ancestor s true i.castSucc k.succ x)
          (Cal.ancestor s true i.castSucc k.castSucc x)) =
          (s.grid hs true i).Q φ ((s.grid hs true i).index x) x := by
        rw [Finset.prod_singleton]
        exact congrArg₂ ((s.grid hs true i).Q φ) h1 (CalCancelLocalisation.ancestor_self i hs x)
      unfold Cal.bumpWeight
      rw [hfil]
      by_cases hx : (s.grid hs true i).index x = y
      · rw [ite_eq_left hx, ite_eq_left (h1.trans hx)]
        refine h2.trans ?_
        rw [hx]
      · rw [ite_eq_right hx, ite_eq_right fun h => hx (h1.symm.trans h)]
    refine ⟨fun x => Cal.bumpWeight s hs true φ i.castSucc i.succ y x, fun x => ?_, ?_,
      fun x hx => ?_, fun f => rfl⟩
    · dsimp only
      rw [hw x]
      split_ifs
      · exact CompactGridFacts.Q_nonneg hφ _ _ _
      · exact le_rfl
    · refine (Finset.sum_le_sum fun x _ => ?_).trans_eq
        (CompactGridFacts.Q_sum hφ hg hL y)
      rw [hw x]
      split_ifs
      · exact le_rfl
      · exact CompactGridFacts.Q_nonneg hφ _ _ _
    · by_contra h
      exact hx ((hw x).trans (ite_eq_right h))

variable {d sL : ℕ} {sH sβ sD₀ : ℝ} {sR smesh : ℕ}
  {hs : (sch d sL sH sβ sD₀ sR smesh).Valid}
  {D : Chain (sch d sL sH sβ sD₀ sR smesh) hs} {r : Rules}
  {i : Fin (sch d sL sH sβ sD₀ sR smesh).J}
  {F : Frozen ((sch d sL sH sβ sD₀ sR smesh).grid hs true i) (d + 1)}
  {l : ℕ} {S : SmoothTests (sch d sL sH sβ sD₀ sR smesh) l}
  {i₀ i₁ : Fin ((sch d sL sH sβ sD₀ sR smesh).J + 1)} {m : ℕ} {ε B C c : ℝ} {P : ℕ}
  {FF : TensorTests (sch d sL sH sβ sD₀ sR smesh) l}

/-- **The derivative of the first localised test** of one step. -/
theorem derivativeLe_of_step {N : ℕ} (h : StepFacts D r i F)
    (J : Jets ((sch d sL sH sβ sD₀ sR smesh).grid hs true i) d F)
    (K : Blocks ((sch d sL sH sβ sD₀ sR smesh).grid hs true i) d F N) {E : ℝ} (hE0 : 0 ≤ E)
    (hE₁ : ∀ o : ((sch d sL sH sβ sD₀ sR smesh).grid hs true i).X,
      ∑ y, Real.exp (-J.κ * siteDist o y) ≤ E)
    (hE₂ : ∀ o : ((sch d sL sH sβ sD₀ sR smesh).grid hs true i).Y,
      ∑ y, Real.exp (-J.χ * siteDist o y) ≤ E)
    (hE₃ : ∀ o : ((sch d sL sH sβ sD₀ sR smesh).grid hs true i).Y,
      ∑ y, Real.exp (-J.α * siteDist o y) ≤ E)
    (hb : 1 ≤ F.b) {χ : PassProfile 1 2} {mode : Option Bool}
    {child : ∀ i : Fin (sch d sL sH sβ sD₀ sR smesh).J,
      (sch d sL sH sβ sD₀ sR smesh).LevelSite true i.succ →
      (sch d sL sH sβ sD₀ sR smesh).LevelSite true i.castSucc}
    (hchild : mode = none → ∀ y, ((sch d sL sH sβ sD₀ sR smesh).grid hs true i).index
      (child i y) = y)
    (hT : TestBounds D r l i₀ i₁ B C c P FF) (hgeo : S.Geometry i₀ i₁ m)
    (hR : S.Recursive D r χ mode child i₀ i₁ m ε FF) (hreg : S.Regular hs mode i₀ i₁ m ε B)
    (hi : i.castSucc = i₀) (hi1 : i.succ ≤ i₁) (hε : 0 < ε)
    (hκ : 3 * ε ≤ min r.t.ε (r.t.τ / 2) / 2) (hm : 40 ≤ m) (hmε : 6 * (m : ℝ) * ε ≤ 1)
    (hB : 0 ≤ B) (hL : 10 ≤ ((sch d sL sH sβ sD₀ sR smesh).grid hs true i).L) {Pm : ℝ}
    (hPm0 : 0 ≤ Pm)
    (hPm : ∀ y : ((sch d sL sH sβ sD₀ sR smesh).grid hs true i).Y,
      patchConst J E N (Compact.ball y (m / 2)).card
        (freeSites ((sch d sL sH sβ sD₀ sR smesh).grid hs true i)
          (Compact.ball y (m / 2))).card (1 + 2 * m) ≤ Pm)
    {Kh : ℝ} (hKh0 : 0 ≤ Kh)
    (hdiff : ∀ v : Amb (d + 1), v ≠ 0 →
      DifferentiableAt ℝ (fun v => harmonic l (hat v)) v)
    (hKh : ∀ e : Sph (d + 1), ∀ h : Amb (d + 1),
      ‖fderiv ℝ (fun v => harmonic l (hat v)) (e : Amb (d + 1)) h‖ ≤ Kh * ‖h‖)
    (hnorm : 1 ≤ l → ∀ e : Sph (d + 1), ‖harmonic l (e : Amb (d + 1))‖ = 1)
    (hKl : l = 0 → Kh = 0)
    (y : (sch d sL sH sβ sD₀ sR smesh).LevelSite true i.succ) :
    S.derivativeLe hs i.succ y m ε (2 * B * Pm + B * Kh) := by
  let g := (sch d sL sH sβ sD₀ sR smesh).grid hs true i
  let _ := (sch d sL sH sβ sD₀ sR smesh).levelNeZero hs true i.succ
  let _ := (sch d sL sH sβ sD₀ sR smesh).levelNeZero hs true i.castSucc
  let _ : NeZero g.fine := (sch d sL sH sβ sD₀ sR smesh).levelNeZero hs true i.castSucc
  let _ : NeZero g.coarse := (sch d sL sH sβ sD₀ sR smesh).levelNeZero hs true i.succ
  change ∀ V : Level (sch d sL sH sβ sD₀ sR smesh) true i.succ, cancelGood i.succ y m ε V →
    ∀ w : (sch d sL sH sβ sD₀ sR smesh).LevelSite true i.succ → Amb (d + 1),
      (∀ z, ⟪(V z : Amb (d + 1)), w z⟫ = 0 ∧ ‖w z‖ ≤ 1 + siteDist z y) →
      ‖fderiv ℝ (normalizedExtension (S.remainder i.succ y))
        (fun z => (V z : Amb (d + 1))) w‖ ≤ 2 * B * Pm + B * Kh
  intro V hV w hw
  have h01 : i₀ < i.succ := hi ▸ Fin.castSucc_lt_succ
  obtain ⟨-, hSb, -, hSal, -, -, U, hU, hUm, hfU⟩ := hreg i.succ h01 hi1 y
  set f : ((sch d sL sH sβ sD₀ sR smesh).LevelSite true i.succ → Amb (d + 1))
      → Tensor (d + 1) l := normalizedExtension (S.f i.succ y) with hf
  have hmain : ∀ V : Level (sch d sL sH sβ sD₀ sR smesh) true i.succ,
      cancelGood i.succ y m ε V →
      ∀ w : (sch d sL sH sβ sD₀ sR smesh).LevelSite true i.succ → Amb (d + 1),
      (∀ z, ⟪(V z : Amb (d + 1)), w z⟫ = 0 ∧ ‖w z‖ ≤ 1 + siteDist z y) →
      ‖fderiv ℝ f (fun z => (V z : Amb (d + 1))) w‖ ≤ 2 * B * Pm := by
    refine norm_fderiv_le_of_strict (x := y) (m := m) (ε := ε) hU hfU hε hmε
      (fun V hV => hUm V hV) (fun z => 1 + (siteDist z y : ℝ)) fun V hVs w hw => ?_
    set line0 : ℝ → (sch d sL sH sβ sD₀ sR smesh).LevelSite true i.succ → Amb (d + 1) :=
      fun s z => (V z : Amb (d + 1)) + s • w z with hline0
    have hne : ∀ s z, line0 s z ≠ 0 := by
      intro s z h0
      have h1 : ‖line0 s z‖ ^ 2 = 1 + ‖s • w z‖ ^ 2 := by
        rw [hline0]
        dsimp only
        rw [norm_add_sq_real, real_inner_smul_right, (hw z).1, norm_eq_of_mem_sphere (V z)]
        ring
      rw [h0, norm_zero] at h1
      nlinarith [sq_nonneg ‖s • w z‖]
    set Vs : ℝ → Level (sch d sL sH sβ sD₀ sR smesh) true i.succ :=
      fun s => units (line0 s) (hne s) with hVsdef
    have hchord : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ e : Bond ((sch d sL sH sβ sD₀ sR smesh).sideAt true
        i.succ), e.1 ∈ Compact.ball y m → e.tip ∈ Compact.ball y m → chord (Vs s) e < 3 * ε := by
      refine eventually_all.2 fun e => ?_
      by_cases h1 : e.1 ∈ Compact.ball y m ∧ e.tip ∈ Compact.ball y m
      swap
      · exact Eventually.of_forall fun s h2 h3 => (h1 ⟨h2, h3⟩).elim
      have hc : ∀ z, ContinuousAt (fun s => hat (line0 s z)) 0 := fun z =>
        (contDiffAt_hat_comp (f := fun s => line0 s z) (p := (0 : ℝ))
          (by rw [hline0]; fun_prop) (hne 0 z)).continuousAt
      have h0 : ‖hat (line0 0 e.1) - hat (line0 0 e.tip)‖ < 3 * ε := by
        have hz : ∀ z, hat (line0 0 z) = (V z : Amb (d + 1)) := fun z => by
          have e0 : line0 0 z = (V z : Amb (d + 1)) := by
            rw [hline0]
            dsimp only
            rw [zero_smul, add_zero]
          rw [e0]
          exact hat_of_unit (norm_eq_of_mem_sphere (V z))
        rw [hz, hz]
        exact hVs e h1.1 h1.2
      have h2 := ((hc e.1).sub (hc e.tip)).norm.eventually_lt_const h0
      filter_upwards [h2] with s hs' _ _
      exact hs'
    obtain ⟨c, hc0, hc1, hcx, hcf⟩ := exists_mode_weights (l := l) hs i K.legal hL
      h.valid.2.2.2.1 mode child hchild y
    set Φ : g.X → ℝ → Tensor (d + 1) l := fun x s => ∫ q,
      (if cancelGood i.castSucc x m (ε / 3) q then
        FF i.castSucc x (q ∘ S.retraction i.castSucc x) else 0)
      ∂pinned D r i (Compact.ball y (m / 2)) (Vs s ∘ S.retraction i.succ y)
        (fun z => (D.laws true).centres i (Vs s ∘ S.retraction i.succ y) z.val) with hΦ
    have hrec : ∀ᶠ s in 𝓝 (0 : ℝ), f (line0 s) = ∑ x, c x • Φ x s := by
      filter_upwards [hchord] with s hs'
      have h1 := hR i hi.symm.le hi1 y (Vs s) fun e h1 h2 => (hs' e h1 h2).le
      simp only [ite_eq_left hi] at h1
      have h2 : f (line0 s) = S.f i.succ y (Vs s) := by
        rw [hf]
        exact normalizedExtension_units _ (hne s)
      rw [h2]
      have h3 := hcf fun x => Φ x s
      rcases mode with _ | (_ | _) <;> exact h1.trans h3
    have hD : ∀ x, ∃ Dx : Tensor (d + 1) l, ‖c x • Dx‖ ≤ c x * (2 * B * Pm) ∧
        HasDerivAt (fun s => c x • Φ x s) (c x • Dx) 0 := by
      intro x
      by_cases hx : c x = 0
      · refine ⟨0, ?_, ?_⟩
        · rw [smul_zero, norm_zero, hx, zero_mul]
        · simp only [hx, zero_smul]
          exact hasDerivAt_const _ _
      obtain ⟨Dx, hDn, hDd⟩ := exists_deriv_mean (S := S) h J K hE0 hE₁ hE₂ hE₃ hb hT hgeo hi
        hi1 hε hκ hm hB hL y (hPm y) V (fun e h1 h2 => (hVs e h1 h2).le) w hw Vs
        (fun s z => rfl) x (hcx x hx)
      refine ⟨Dx, ?_, hDd.const_smul (c x)⟩
      rw [norm_smul, Real.norm_of_nonneg (hc0 x)]
      exact mul_le_mul_of_nonneg_left hDn (hc0 x)
    choose Dx hDn hDd using hD
    have hsum : HasDerivAt (fun s => ∑ x, c x • Φ x s) (∑ x, c x • Dx x) 0 :=
      HasDerivAt.fun_sum fun x _ => hDd x
    have h0 : line0 0 = fun z => (V z : Amb (d + 1)) := by
      funext z
      rw [hline0]
      dsimp only
      rw [zero_smul, add_zero]
    have hfd : DifferentiableAt ℝ f (fun z => (V z : Amb (d + 1))) :=
      (hfU.contDiffAt (hU.mem_nhds (hUm V fun e h1 h2 => (hVs e h1 h2).le))).differentiableAt
        one_ne_zero
    have hl : HasDerivAt line0 w 0 := by
      refine hasDerivAt_pi.2 fun z => ?_
      rw [hline0]
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (w z)).const_add (V z : Amb (d + 1))
    have hchain : HasDerivAt (fun s => f (line0 s))
        (fderiv ℝ f (fun z => (V z : Amb (d + 1))) w) 0 := by
      have h2 : HasFDerivAt f (fderiv ℝ f (fun z => (V z : Amb (d + 1)))) (line0 0) := by
        rw [h0]
        exact hfd.hasFDerivAt
      exact h2.comp_hasDerivAt 0 hl
    rw [hchain.unique (hsum.congr_of_eventuallyEq hrec)]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun x _ => hDn x).trans ?_)
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left (mul_nonneg (mul_nonneg zero_le_two hB) hPm0) hc1
  set v : (sch d sL sH sβ sD₀ sR smesh).LevelSite true i.succ → Amb (d + 1) :=
    fun z => (V z : Amb (d + 1)) with hv
  have hvne : ∀ z, v z ≠ 0 := coe_nonzero V
  have heq : normalizedExtension (S.remainder i.succ y) =ᶠ[𝓝 v]
      fun u => f u - S.coeff i.succ y • harmonic l (hat (u y)) := by
    filter_upwards [isOpen_nonzero.mem_nhds hvne] with u hu
    rw [hf, normalizedExtension_units _ hu, normalizedExtension_units _ hu]
    rfl
  have hfd : DifferentiableAt ℝ f v :=
    (hfU.contDiffAt (hU.mem_nhds (hUm V hV))).differentiableAt one_ne_zero
  set hh : Amb (d + 1) → Tensor (d + 1) l := fun v => harmonic l (hat v) with hhdef
  have hhd : HasFDerivAt (fun u : (sch d sL sH sβ sD₀ sR smesh).LevelSite true i.succ
        → Amb (d + 1) => hh (u y))
      ((fderiv ℝ hh (v y)).comp (ContinuousLinearMap.proj y)) v := by
    have h1 : HasFDerivAt hh (fderiv ℝ hh (v y)) (v y) := (hdiff (v y) (hvne y)).hasFDerivAt
    exact h1.comp v (ContinuousLinearMap.proj y :
      ((sch d sL sH sβ sD₀ sR smesh).LevelSite true i.succ → Amb (d + 1))
        →L[ℝ] Amb (d + 1)).hasFDerivAt
  have hrem : HasFDerivAt (normalizedExtension (S.remainder i.succ y))
      (fderiv ℝ f v - S.coeff i.succ y •
        (fderiv ℝ hh (v y)).comp (ContinuousLinearMap.proj y)) v :=
    (hfd.hasFDerivAt.sub (hhd.const_smul (S.coeff i.succ y))).congr_of_eventuallyEq heq
  rw [hrem.fderiv]
  change ‖fderiv ℝ f v w - S.coeff i.succ y • fderiv ℝ hh (v y) (w y)‖ ≤ _
  refine (norm_sub_le _ _).trans (add_le_add (hmain V hV w hw) ?_)
  have hwy : ‖w y‖ ≤ 1 := by
    have h1 := (hw y).2
    rw [(Bg.PathGeometry.dist_zero_iff y y).2 rfl, Nat.cast_zero, add_zero] at h1
    exact h1
  have h1 : ‖fderiv ℝ hh (v y) (w y)‖ ≤ Kh := by
    refine (hKh (V y) (w y)).trans ?_
    exact mul_le_of_le_one_right hKh0 hwy
  rw [norm_smul]
  rcases Nat.eq_zero_or_pos l with hl | hl
  · have h2 : ‖fderiv ℝ hh (v y) (w y)‖ = 0 :=
      le_antisymm (h1.trans_eq (hKl hl)) (norm_nonneg _)
    rw [h2, mul_zero, hKl hl, mul_zero]
  · have hcoeff : ‖S.coeff i.succ y‖ ≤ B := by
      have h2 := hSb fun _ => V y
      rw [hSal (V y), norm_smul, hnorm hl (V y), mul_one] at h2
      exact h2
    exact mul_le_mul hcoeff h1 (norm_nonneg _) hB

/-- The facts on one step, from its conditional data. -/
theorem stepFacts_of_input
    {W : ConditionalData ((sch d sL sH sβ sD₀ sR smesh).grid hs true i) d}
    {c' B' aPred csp M' p Cc ac Ch ch vh : ℝ} {M Ader : ℕ → ℝ} {j : ℕ}
    (hW : W.Input c' B' aPred csp M' p Cc ac Ch ch vh M Ader j) (hr : r.Valid)
    (hD : r.ChainInput D) (hσ : r.t.σ ≤ 1 / 2)
    (hL : 10 ≤ ((sch d sL sH sβ sD₀ sR smesh).grid hs true i).L)
    (hτ : r.t.τ ≤ 1 / (8 * ((sch d sL sH sβ sD₀ sR smesh).grid hs true i).L))
    (hWt : W.tests = r.t) (hWφ : W.φ = r.φ) (hWb : W.b = D.b i.val)
    (hWU : W.incoming.U = (D.laws true).U i.castSucc)
    (hWS : W.centres = (D.laws true).centres i) (hWZ : W.Z = (D.laws true).Zstep i)
    (hker : ∀ Bl : Finset ((sch d sL sH sβ sD₀ sR smesh).grid hs true i).Y,
      ∀ V ∈ levelSupport D r.t true i.succ, ∀ a,
      pinnedAdmissible Bl r.t ((D.laws true).centres i) V a →
      0 < ∫ u, pinnedWeight Bl r.φ r.t (D.b i.val) ((D.laws true).U i.castSucc)
        ((D.laws true).centres i) ((D.laws true).Zstep i) V a u
        ∂productUnif (freeSites ((sch d sL sH sβ sD₀ sR smesh).grid hs true i) Bl) (d + 1)) :
    StepFacts D r i (frozenOf W) := by
  have hsm := frozenOf_smooth hW (by rw [hWt]; exact hσ) hL (by rw [hWt]; exact hτ)
  obtain ⟨φ, t, b, I, S, Z, q1, q2, q3, q4⟩ := W
  dsimp only at hWt hWφ hWb hWU hWS hWZ
  subst hWt hWφ hWb hWS hWZ
  refine
    { valid := hr
      chain := hD
      smooth := hsm
      t := rfl
      centres := rfl
      law := fun Bl V a => ?_
      disk := (CalResidualAgreement.stageFacts hr hD i).disk
      pos := fun Bl V hV a ha => ?_ }
  · change _ = pinnedLaw Bl r.φ r.t (D.b i.val) I.U ((D.laws true).centres i)
      ((D.laws true).Zstep i) V a
    rw [hWU]
    rfl
  · change 0 < ∫ u, pinnedWeight Bl r.φ r.t (D.b i.val) I.U ((D.laws true).centres i)
      ((D.laws true).Zstep i) V a u ∂_
    rw [hWU]
    exact hker Bl V hV a ha

/-- The bound of the pinned derivative on a patch of blocks. -/
theorem patch_bound {g : Grid} {d : ℕ} {F : Frozen g (d + 1)} (J : Jets g d F)
    (hg : g.Legal) {E : ℝ} (hE0 : 0 ≤ E) (hb : 1 ≤ F.b) {m : ℕ}
    (hm : ((m : ℝ) + 1) ^ 5 ≤ F.b) (hσ : 0 < F.t.σ) (y : g.Y) :
    patchConst J E ((g.L + 1) ^ 2) (Compact.ball y (m / 2)).card
        (freeSites g (Compact.ball y (m / 2))).card (1 + 2 * m)
      ≤ (2 * lineConst J E ((g.L + 1) ^ 2)
          + 4 * (((g.L + 1) ^ 2 : ℕ) : ℝ) * (J.A * E) * ((d : ℝ) + 2 * spinConst J E)
            / F.t.σ ^ 2) * F.b ^ 2 := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hk : (Compact.ball y (m / 2)).card ≤ (m + 1) ^ 2 :=
    (CalCancelLocalisation.card_patch_le y (m / 2)).trans (Nat.pow_le_pow_left (by omega) 2)
  exact patchConst_le J hE0 (H := 1 + 2 * (m : ℝ)) (by positivity) (by linarith) hk
    (card_free_le g hg (Compact.ball y (m / 2))) hb hm hσ

private theorem final_le {B Kc Kh b : ℝ} (hB : 0 ≤ B) (hKh : 0 ≤ Kh) (hb : 1 ≤ b) :
    2 * B * (Kc * b ^ 2) + B * Kh ≤ (2 * B * Kc + B * Kh + 1) * b ^ (2 : ℝ) := by
  rw [Real.rpow_two]
  have hb2 : (1 : ℝ) ≤ b ^ 2 := one_le_pow₀ hb
  have h1 : B * Kh ≤ B * Kh * b ^ 2 := le_mul_of_one_le_right (mul_nonneg hB hKh) hb2
  have e : (2 * B * Kc + B * Kh + 1) * b ^ 2
      = 2 * B * (Kc * b ^ 2) + B * Kh * b ^ 2 + b ^ 2 := by ring
  rw [e]
  linarith only [h1, hb2]

/-- The constant of the derivative along the coarse line, in terms of the rules. -/
@[expose] noncomputable def clConst (r : Rules) (N : ℕ) (E M₀ Pp Ch vh : ℝ) : ℝ :=
  N * (|r.Ader 1| * E)
      * ((2 * r.B + r.M' * Real.exp r.csp) * E + (r.B * E + M₀) + Pp)
    + 2 * (1 + 2 * (|r.Ader 1| * E))
    + (2 * Ch + Ch * Real.exp vh) * E * (N * (|r.Ader 1| * E) + 1)
    + N * Ch * (|r.Ader 1| * E)

/-- The constant of the derivative along a free spin, in terms of the rules. -/
@[expose] noncomputable def csConst (r : Rules) (E M₀ Pp Ch : ℝ) : ℝ :=
  r.B * E + M₀ + 4 + Pp + Ch

/-- The frozen density of one step of a chain, with its bounds. -/
theorem exists_step_jets (hr : r.Valid) (hD : r.ChainInput D) (hσ : r.t.σ ≤ 1 / 2)
    (hL : 10 ≤ ((sch d sL sH sβ sD₀ sR smesh).grid hs true i).L)
    (hτ : r.t.τ ≤ 1 / (8 * ((sch d sL sH sβ sD₀ sR smesh).grid hs true i).L))
    {trunc : PassProfile (1/32) (1/16)} {radial : PassProfile (1/4) (1/2)}
    {penCut : PassProfile (2*r.t.σ^2) (4*r.t.σ^2)} {wallCut : PassProfile 1 2}
    {Ch ch vh M₀ Pp E : ℝ} (hCh : 0 ≤ Ch) (hch : 0 < ch) (hvh : 0 < vh) (hM₀ : 0 ≤ M₀)
    (hPp0 : 0 ≤ Pp)
    (hPp : ∀ s ∈ Icc (0 : ℝ) 2, |deriv (penaltyAt r.t (r.t.kpen * r.t.δ)) s| ≤ Pp)
    (hb : 1 ≤ D.b i.val)
    (hW : (CalCancelLocalisation.stepCond r D i trunc radial penCut wallCut).Input r.c r.B
      r.aPred r.csp r.M' r.p r.Cc r.ac Ch ch vh (fun _ => M₀) r.Ader r.j)
    (hker : ∀ Bl : Finset ((sch d sL sH sβ sD₀ sR smesh).grid hs true i).Y,
      ∀ V ∈ levelSupport D r.t true i.succ, ∀ a,
      pinnedAdmissible Bl r.t ((D.laws true).centres i) V a →
      0 < ∫ u, pinnedWeight Bl r.φ r.t (D.b i.val) ((D.laws true).U i.castSucc)
        ((D.laws true).centres i) ((D.laws true).Zstep i) V a u
        ∂productUnif (freeSites ((sch d sL sH sβ sD₀ sR smesh).grid hs true i) Bl) (d + 1)) :
    ∃ (F : Frozen ((sch d sL sH sβ sD₀ sR smesh).grid hs true i) (d + 1))
      (J : Jets ((sch d sL sH sβ sD₀ sR smesh).grid hs true i) d F),
      StepFacts D r i F ∧
      Nonempty (Blocks ((sch d sL sH sβ sD₀ sR smesh).grid hs true i) d F
        ((((sch d sL sH sβ sD₀ sR smesh).grid hs true i).L + 1) ^ 2)) ∧
      F.b = D.b i.val ∧ F.t = r.t ∧ J.κ = r.csp ∧ J.χ = vh ∧ J.α = r.ac ∧
      J.A = |r.Ader 1| ∧
      lineConst J E ((((sch d sL sH sβ sD₀ sR smesh).grid hs true i).L + 1) ^ 2)
        = clConst r ((((sch d sL sH sβ sD₀ sR smesh).grid hs true i).L + 1) ^ 2) E M₀ Pp Ch vh ∧
      spinConst J E = csConst r E M₀ Pp Ch := by
  have hZ : (CalCancelLocalisation.stepCond r D i trunc radial penCut wallCut).Z
      = (D.laws true).Zstep i := by
    obtain ⟨-, -, -, -, -, -, hHE, -⟩ := id hD
    let _ := (D.steps true i).order
    obtain ⟨-, -, -, -, -, hZ⟩ := (hHE true).2.2.1 i
    exact hZ.symm
  obtain ⟨W, hWdef⟩ : ∃ W, CalCancelLocalisation.stepCond r D i trunc radial penCut wallCut = W :=
    ⟨_, rfl⟩
  have hWt : W.tests = r.t := by rw [← hWdef]; rfl
  have hWφ : W.φ = r.φ := by rw [← hWdef]; rfl
  have hWb : W.b = D.b i.val := by rw [← hWdef]; rfl
  have hWU : W.incoming.U = (D.laws true).U i.castSucc := by rw [← hWdef]; rfl
  have hWS : W.centres = (D.laws true).centres i := by rw [← hWdef]; rfl
  rw [hWdef] at hW hZ
  obtain ⟨-, -, -, -, -, -, -, -, hM', -, -, -, -, -, -, hcsp, -, -, -, -, -, -, -, hB, -, -,
    hac, -⟩ := id hr
  have facts : StepFacts D r i (frozenOf W) :=
    stepFacts_of_input hW hr hD hσ hL hτ hWt hWφ hWb hWU hWS hZ hker
  have hWτ : W.tests.τ ≤ 1 / (8 * ((sch d sL sH sβ sD₀ sR smesh).grid hs true i).L) := by
    rw [hWt]
    exact hτ
  have hb0 : 0 ≤ W.b := by
    rw [hWb]
    exact zero_le_one.trans hb
  have hPp' : ∀ s ∈ Icc (0 : ℝ) 2,
      |deriv (penaltyAt W.tests (W.tests.kpen * W.tests.δ)) s| ≤ Pp := by
    rw [hWt]
    exact hPp
  obtain ⟨J, hJK, hJκ, hJM, hJM', hJA, hJα, hJZ, hJχ, hJz, hJP⟩ := exists_jets hW rfl hM₀
    hM'.le hB.le hcsp hac hCh hch hvh hb0 hPp0 hPp'
  refine ⟨frozenOf W, J, facts, exists_blocks hW hL hWτ, hWb, hWt, hJκ, hJχ, hJα, hJA, ?_, ?_⟩
  · unfold lineConst clConst
    rw [hJK, hJκ, hJM, hJM', hJA, hJZ, hJχ, hJz, hJP]
  · unfold spinConst csConst
    rw [hJK, hJM, hJP, hJZ]

end SigmaModel.CalCancelFirstDerivative

namespace SigmaModel

open MeasureTheory Set Filter Compact Stiff Cal CalCancelFirstDerivative

/-- **The derivative of the first localised test**, P2:L4904–4912. -/
theorem CalCancelFirstDerivative.proof : CalCancelFirstDerivative.Stmt := by
  unfold CalCancelFirstDerivative.Stmt
  refine Cal.forLargeRules_mono ?_ smallRules
  intro r hr ⟨hσ, hτ8⟩
  obtain ⟨hn, hL10, -, hφ, htv, -, -, hM, hM', -, -, -, -, -, -, hcsp, -, hα, -, -, -, -, hc,
    hB, -, -, hac, -, -, -, -, hCm, hcD, hcP, -⟩ := id hr
  obtain ⟨d, hd⟩ : ∃ d, r.n = d + 1 := ⟨r.n - 1, by omega⟩
  have hd2 : 2 ≤ d := by omega
  obtain ⟨vh, hvh, hci⟩ := CalCancelLocalisation.chain_input ChainConditional.proof d hd2 r.φ
    hφ r.α hα
  obtain ⟨Ch, ch, b₁, hCh, hch, hci⟩ := hci r rfl rfl hc hCm hcD hcP htv
  obtain ⟨H₀, hH₀, hker⟩ := CalPinnedKernel.proof r hr
  refine ⟨H₀, hH₀, fun l B C c P hB0 _ _ χ => ⟨2, two_pos, fun Dpatch Dlag hDp _ => ?_⟩⟩
  have hτ : 0 < r.t.τ := htv.2.2.2.2.1
  have hε0 : 0 < r.t.ε := htv.2.2.2.2.2.2.2.2.2.2.2.1
  have hσ0 : 0 < r.t.σ := htv.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨E1, hE1, hs1⟩ := CompactLocalCentres.exp_siteDist_sum hcsp
  obtain ⟨E2, -, hs2⟩ := CompactLocalCentres.exp_siteDist_sum hvh
  obtain ⟨E3, -, hs3⟩ := CompactLocalCentres.exp_siteDist_sum hac
  set E := max (max E1 E2) E3 with hE
  have hE0 : 0 ≤ E :=
    (zero_le_one.trans hE1).trans ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨Pp, hPp0, hPp⟩ := exists_deriv_penaltyAt_le r.t (r.t.kpen * r.t.δ) 2
  set M₀ : ℝ := ∑ k ∈ Finset.range 9, |r.M k| with hM₀def
  have hM₀0 : 0 ≤ M₀ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hM₀ : ∀ k ≤ 8, r.M k ≤ M₀ := fun k hk =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun k => |r.M k|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega)))
  obtain ⟨Kh, hKh0, hdiff, hKh, hnorm, hKl⟩ :=
    exists_harmonic_bound (d + 1) l (by omega)
  set N : ℕ := (r.L + 1) ^ 2 with hN
  set Cl : ℝ := clConst r N E M₀ Pp Ch vh with hCl
  set Cs : ℝ := csConst r E M₀ Pp Ch with hCs
  set Kc : ℝ := 2 * Cl + 4 * N * (|r.Ader 1| * E) * ((d : ℝ) + 2 * Cs) / r.t.σ ^ 2 with hKc
  have hCl0 : 0 ≤ Cl := by
    have h1 := hM'.le
    rw [hCl, clConst]
    positivity
  have hCs0 : 0 ≤ Cs := by
    rw [hCs, csConst]
    positivity
  have hKc0 : 0 ≤ Kc := by
    rw [hKc]
    positivity
  have hκ0 : 0 < min r.t.ε (r.t.τ / 2) / 2 := by
    have := lt_min hε0 (half_pos hτ)
    positivity
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.1 ((eventually_scales hκ0 hDp).and
    (eventually_ge_atTop (max b₁ (r.t.τ ^ 2)⁻¹)))
  refine ⟨2 * B * Kc + B * Kh + 1, max b₀ 1, by positivity, le_max_right _ _, ?_⟩
  intro s hs D hH Ev hEv i₀ i₁ hi01 b m ε hb _ mode child FF hTP hT S hgeo hR hreg i hi x
  have hD : r.ChainInput D := hEv.1
  obtain ⟨sn, sL, sH, sβ, sD₀, sR, smesh⟩ := s
  have hsn : sn = d + 1 := by
    have h1 : sn = r.n := hD.1
    omega
  subst hsn
  have hsL : sL = r.L := hD.2.1
  obtain ⟨⟨h40, hε3, hmε, hm5, hb1⟩, hbb⟩ := hb₀ b ((le_max_left _ _).trans hb)
  have hbi : D.b i.val = b := by
    change D.b i.val = D.b i₀.val
    rw [← hi]
    rfl
  obtain ⟨trunc⟩ := CompactPassProfileExists.proof (1 / 32) (1 / 16) (by norm_num)
  obtain ⟨radial⟩ := CompactPassProfileExists.proof (1 / 4) (1 / 2) (by norm_num)
  obtain ⟨penCut⟩ := CompactPassProfileExists.proof (2 * r.t.σ ^ 2) (4 * r.t.σ ^ 2)
    (by have := pow_pos hσ0 2; linarith)
  obtain ⟨wallCut⟩ := CompactPassProfileExists.proof 1 2 (by norm_num)
  obtain ⟨hW, -⟩ := hci sL sH sβ sD₀ sR smesh hs D hD i
    (by rw [hbi]; exact (le_max_left _ _).trans hbb)
    (by rw [hbi]; exact (le_max_right _ _).trans hbb) M₀ hM₀ trunc radial penCut wallCut
  have hgL : ((sch d sL sH sβ sD₀ sR smesh).grid hs true i).L = r.L := hsL
  have hL : 10 ≤ ((sch d sL sH sβ sD₀ sR smesh).grid hs true i).L := by
    rw [hgL]
    exact hL10
  have hτ' : r.t.τ ≤ 1 / (8 * ((sch d sL sH sβ sD₀ sR smesh).grid hs true i).L) := by
    rw [hgL]
    exact hτ8
  obtain ⟨F, J, facts, ⟨Kb⟩, hFb, hFt, hJκ, hJχ, hJα, hJA, hline, hspin⟩ :=
    exists_step_jets (E := E) hr hD hσ hL hτ' hCh.le hch hvh hM₀0 hPp0 hPp
      (by rw [hbi]; exact hb1) hW fun Bl V hV a ha => by
        obtain ⟨K, -, hK⟩ := hker _ hs D hH hD i Bl
        exact ((hK V hV).1 a ha).2.1
  rw [hbi] at hFb
  have hFb1 : 1 ≤ F.b := by rw [hFb]; exact hb1
  have hFm : ((m : ℝ) + 1) ^ 5 ≤ F.b := by rw [hFb]; exact hm5
  rw [hgL] at hline
  have hKbN : (((sch d sL sH sβ sD₀ sR smesh).grid hs true i).L + 1) ^ 2 = N := by rw [hgL]
  have hPm : ∀ y : ((sch d sL sH sβ sD₀ sR smesh).grid hs true i).Y,
      patchConst J E ((((sch d sL sH sβ sD₀ sR smesh).grid hs true i).L + 1) ^ 2)
        (Compact.ball y (m / 2)).card
        (freeSites ((sch d sL sH sβ sD₀ sR smesh).grid hs true i)
          (Compact.ball y (m / 2))).card (1 + 2 * m) ≤ Kc * b ^ 2 := by
    intro y
    have h1 := patch_bound J Kb.legal hE0 hFb1 hFm (by rw [hFt]; exact hσ0) y
    refine h1.trans_eq ?_
    rw [hgL, hline, hspin, hJA, hFb, hFt]
  have hmain := derivativeLe_of_step (Pm := Kc * b ^ 2) facts J Kb hE0
    (fun o => by rw [hJκ]; exact (hs1 _ o).trans ((le_max_left _ _).trans (le_max_left _ _)))
    (fun o => by rw [hJχ]; exact (hs2 _ o).trans ((le_max_right _ _).trans (le_max_left _ _)))
    (fun o => by rw [hJα]; exact (hs3 _ o).trans (le_max_right _ _))
    hFb1 (fun h y => hTP.1 h i y) hT hgeo hR hreg hi
    (by
      rw [← hi] at hi01
      exact Fin.castSucc_lt_iff_succ_le.1 hi01)
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le hb1) _)
    hε3 h40 hmε hB0.le hL (mul_nonneg hKc0 (sq_nonneg _)) hPm hKh0 hdiff hKh hnorm hKl x
  exact Cal.SmoothTests.derivativeLe_mono hmain (final_le hB0.le hKh0 hb1)

end SigmaModel
