module

public import SigmaModel.Statements.Lift.FlatParts
import SigmaModel.Proofs.Lift.FlatKinetic.KineticIdentity
import SigmaModel.Proofs.Lift.FlatKinetic.ChordJets
import SigmaModel.Proofs.Lift.FlatKinetic.JetBounds
import SigmaModel.Proofs.Lift.Chart.Scales

/-!
# `LiftFlatKinetic`

L3870 and L3890–L3896. The normal products give the local quartic, and the
exponential tail allows the full kinetic form in the comparison quadratic.
-/

public section

open ContinuousLinearMap Filter
open scoped RealInnerProductSpace

namespace SigmaModel

open LiftFlatProof

noncomputable section

private theorem jet_inner {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {p : E} {A B : ℝ} {f g : E → Amb n}
    (hf : PointJets 5 p A f) (hg : PointJets 5 p B g) :
    PointJets 5 p (32 * A * B) (fun t => inner ℝ (f t) (g t)) := by
  have he : (fun t => innerSL ℝ (f t) (g t)) = (fun t => inner ℝ (f t) (g t)) := by
    funext t
    exact innerSL_apply_apply ℝ (f t) (g t)
  rw [← he, ← show (2 : ℝ) ^ 5 = 32 by norm_num]
  exact hf.bilinear hg (innerSL ℝ) (norm_innerSL_le ℝ)

private theorem jet_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E} {A B : ℝ} {f g : E → ℝ} (hf : PointJets 5 p A f) (hg : PointJets 5 p B g) :
    PointJets 5 p (32 * A * B) (fun t => f t * g t) := by
  let M : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hM : ‖M‖ ≤ 1 := opNorm_le_bound₂ M zero_le_one fun a b => by
    simp [M, Real.norm_eq_abs]
  simpa only [M, ContinuousLinearMap.mul_apply', show (2 : ℝ) ^ 5 = 32 by norm_num] using
    hf.bilinear hg M hM

private theorem jet_chord {n L : ℕ} [NeZero L] (D : LiftStepData n L) (e : Sph n)
    (x : FineSites D) (p : D.CommonCoords) (hp : p ∈ D.commonBox 58)
    {A : ℝ} (hA : 1 ≤ A) (hg : spinNoise D.strength ≤ 1)
    (hs : 1 ≤ Real.log D.strength)
    (hscale : Real.sqrt n * Real.log D.strength ^ 58 < Real.log D.strength ^ 60 / 2)
    (hsmall : 2 * spinNoise D.strength * Real.log D.strength ^ 60 < 1 / 2)
    (hread : ContDiffAt ℝ 5 (D.readSite e x) p ∧
      ∀ j ≤ 5, ‖iteratedFDeriv ℝ j (D.readSite e x) p‖ ≤ A * spinNoise D.strength ^ j) :
    PointJets 5 p ((A + 4 * Real.sqrt n) * (spinNoise D.strength * Real.log D.strength ^ 58))
      (fun t => D.readSite e x t - (e : Amb n)) := by
  refine ⟨hread.1.sub contDiffAt_const, fun j hj => ?_⟩
  have hnoise : 0 ≤ spinNoise D.strength := by unfold spinNoise; positivity
  have hpow : 1 ≤ Real.log D.strength ^ 58 := one_le_pow₀ hs
  cases j with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    exact (commonChord D e x p hp hs hscale hsmall).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (zero_le_one.trans hA)) (by positivity))
  | succ j =>
    have hj' : ((j + 1 : ℕ) : WithTop ENat) ≤ 5 := by exact_mod_cast hj
    change ‖iteratedFDeriv ℝ (j + 1) (D.readSite e x - (fun _ => (e : Amb n))) p‖ ≤ _
    rw [iteratedFDeriv_sub_apply (hread.1.of_le hj') contDiffAt_const]
    simp only [iteratedFDeriv_succ_const, Pi.zero_apply, sub_zero]
    refine (hread.2 _ hj).trans ?_
    rw [pow_succ]
    calc
      _ ≤ A * spinNoise D.strength :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hnoise
          (pow_le_one₀ hnoise hg)) (zero_le_one.trans hA)
      _ ≤ _ := mul_le_mul (show A ≤ A + 4 * Real.sqrt n from
        le_add_of_nonneg_right (by positivity)) (le_mul_of_one_le_right hnoise hpow)
          hnoise (by positivity)

private theorem jet_tangent {n L : ℕ} [NeZero L] (D : LiftStepData n L) (e : Sph n)
    (x : FineSites D) (p : D.CommonCoords) {C : ℝ}
    (h : PointJets 5 p C (fun t => D.readSite e x t - (e : Amb n))) :
    PointJets 5 p C (tangentSite D e x) := by
  let P : Amb n →L[ℝ] Amb n := ContinuousLinearMap.id ℝ _ -
    (innerSL ℝ (e : Amb n)).smulRight (e : Amb n)
  have hP (v : Amb n) : P v = Bg.spinProj (e : Amb n) v := rfl
  have hn : ‖P‖ ≤ 1 := opNorm_le_bound P zero_le_one (fun v => by
    rw [hP, one_mul]; exact projection_norm e v)
  have he : P (e : Amb n) = 0 := by rw [hP]; simp [Bg.spinProj]
  have hfun : (fun t => P (D.readSite e x t - (e : Amb n))) = tangentSite D e x := by
    funext t
    rw [map_sub, he, sub_zero, hP, tangentSite]
  rw [← hfun]
  exact (h.linear P).weaken (mul_le_of_le_one_left h.nonneg hn)

private theorem jet_height {n L : ℕ} [NeZero L] (D : LiftStepData n L) (e : Sph n)
    (x : FineSites D) (p : D.CommonCoords) {C : ℝ}
    (h : PointJets 5 p C (fun t => D.readSite e x t - (e : Amb n))) :
    PointJets 5 p (32 * C ^ 2) (heightDefect D e x) := by
  have hh := (jet_inner h h).smul (-1 / 2)
  have he : (fun t => (-1 / 2 : ℝ) • inner ℝ (D.readSite e x t - (e : Amb n))
      (D.readSite e x t - (e : Amb n))) = heightDefect D e x := by
    funext t
    rw [height_chord, real_inner_self_eq_norm_sq, smul_eq_mul]
    ring
  rw [← he]
  refine hh.weaken ?_
  rw [abs_of_nonpos (by norm_num : (-1 / 2 : ℝ) ≤ 0)]
  nlinarith [sq_nonneg C]

private theorem jet_normal {n L : ℕ} [NeZero L] (D : LiftStepData n L) (e : Sph n)
    (x y : FineSites D) (p : D.CommonCoords) {C : ℝ}
    (hx : PointJets 5 p C (fun t => D.readSite e x t - (e : Amb n)))
    (hy : PointJets 5 p C (fun t => D.readSite e y t - (e : Amb n))) :
    PointJets 5 p ((2 * 32 ^ 5) * C ^ 6) (normalError D e x y) := by
  have h₁ := jet_height D e x p hx
  have h₂ := jet_height D e y p hy
  have ht := jet_tangent D e x p hx
  have ha := jet_inner ht ht
  have hl := (jet_mul (jet_mul h₁ h₁) h₂).smul (-1 / 2)
  have hr := (jet_mul ha (jet_mul h₂ h₂)).smul (1 / 4)
  have h := hl.add hr
  have he : (fun t => (-1 / 2 : ℝ) • ((heightDefect D e x t * heightDefect D e x t) *
      heightDefect D e y t) + (1 / 4 : ℝ) •
      (inner ℝ (tangentSite D e x t) (tangentSite D e x t) *
        (heightDefect D e y t * heightDefect D e y t))) = normalError D e x y := by
    funext t
    rw [normalError_eq, real_inner_self_eq_norm_sq]
    simp only [smul_eq_mul]
    ring
  rw [← he]
  refine h.weaken ?_
  norm_num [abs_of_nonpos (by norm_num : (-1 / 2 : ℝ) ≤ 0), abs_of_nonneg
    (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  nlinarith [pow_nonneg hx.nonneg 6]

private theorem tail_threshold {c : ℝ} (hc : 0 < c) :
    ∃ B : ℝ, Real.exp 1 < B ∧ ∀ b ≥ B, Real.exp (-c * (1 + Real.log b) ^ 5) ≤ b⁻¹ ^ 2 := by
  refine ⟨Real.exp (2 + 2 / c), Real.exp_lt_exp.mpr ?_, ?_⟩
  · linarith [div_pos (by norm_num : (0 : ℝ) < 2) hc]
  intro b hb
  have hbp := (Real.exp_pos _).trans_le hb
  have hlog := Real.log_le_log (Real.exp_pos _) hb
  rw [Real.log_exp] at hlog
  let s := Real.log b
  have h1 : 1 ≤ s := by dsimp [s]; linarith [div_pos (by norm_num : (0 : ℝ) < 2) hc]
  have h2 : 2 ≤ c * s := by
    have hh := mul_le_mul_of_nonneg_left hlog hc.le
    have he : c * (2 / c) = 2 := by field_simp
    rw [mul_add, he] at hh
    dsimp [s]
    linarith
  have h3 : s ^ 2 ≤ (1 + s) ^ 5 :=
    (pow_le_pow_left₀ (zero_le_one.trans h1) (by linarith) _).trans
      (pow_le_pow_right₀ (by linarith) (by omega))
  have h4 : 2 * s ≤ c * (1 + s) ^ 5 := by
    nlinarith [mul_le_mul_of_nonneg_left h3 hc.le,
      mul_le_mul_of_nonneg_right h2 (zero_le_one.trans h1)]
  rw [← Real.exp_log hbp, ← Real.exp_neg, ← Real.exp_nat_mul, Real.exp_le_exp, Real.log_exp]
  change -c * (1 + s) ^ 5 ≤ (2 : ℝ) * -s
  linarith only [h4]

private theorem site_count {n L : ℕ} [NeZero L] (D : LiftStepData n L)
    (hs : 1 ≤ Real.log D.strength) :
    (Fintype.card (FineSites D) : ℝ) ≤ (4 * (L : ℝ) ^ 2) * Real.log D.strength ^ 80 := by
  simpa only [FineSites, LiftChart.Coord, Fintype.card_prod, Fintype.card_fin,
    Nat.cast_one, mul_one] using LiftChartBounds.aux_card_le 1 L hs

private theorem kineticJets {n L : ℕ} [NeZero L] (D : LiftStepData n L) (e : Sph n)
    (p : D.CommonCoords) {F : FormClass} (hF : IsForm F D.form)
    {A W C : ℝ} (hA : 1 ≤ A) (hW : 0 ≤ W) (hC : 0 ≤ C)
    (hb : Real.exp 1 < D.strength) (hs : 1 ≤ Real.log D.strength)
    (hread : ∀ x, PointJets 5 p ((A + 4 * Real.sqrt n) *
      (spinNoise D.strength * Real.log D.strength ^ 58))
      (fun t => D.readSite e x t - (e : Amb n)))
    (hmass : ∑ z ∈ spinActionSites (1 + Real.log D.strength),
      |spinActionKernel (1 + Real.log D.strength) D.form z| ≤ W)
    (htail : ∀ x, ∑ y, |foldConv ((liftAux L D.strength).per 0)
      (spinActionKernel (1 + Real.log D.strength) D.form) x y - D.fullKinetic x y| ≤
        C * D.strength⁻¹ ^ 2) :
    let δ := fun t : D.CommonCoords =>
      let v := D.commonRead e t
      let ξ := D.chart.flatCoords e t.1 t.2
      LiftActionPart.value D .kinetic v.1 v.2 - LiftActionPart.quadratic D .kinetic t.1 ξ -
        D.strength⁻¹ * ∑ x, D.evalCommon (kineticQuartic D x) (t.1, ξ)
    let M := A + 4 * Real.sqrt n
    PointJets 5 p ((4 * (L : ℝ) ^ 2) * (W * (2 * 32 ^ 5) * M ^ 6 + C * 32 * M ^ 2) *
      D.strength⁻¹ ^ 2 * Real.log D.strength ^ 428) δ := by
  classical
  intro δ M
  let T := (liftAux L D.strength).per 0
  let σ := 1 + Real.log D.strength
  let k := spinActionKernel σ D.form
  let g := spinNoise D.strength
  let s := Real.log D.strength
  let J := M * (g * s ^ 58)
  have hbpos : 0 < D.strength := (Real.exp_pos _).trans hb
  have hg₂ : g ^ 2 = D.strength⁻¹ := by dsimp [g, spinNoise]; rw [inv_pow, Real.sq_sqrt hbpos.le]
  have hg₆ : g ^ 6 = D.strength⁻¹ ^ 3 := by rw [show g ^ 6 = (g ^ 2) ^ 3 by ring, hg₂]
  have hMj : 0 ≤ M := by dsimp [M]; positivity
  have hJ : 0 ≤ J := by dsimp [J, g, s, spinNoise]; positivity
  let P := fun t => ∑ x, ∑ z ∈ spinActionSites σ, k z * normalError D e x (x + T.proj z) t
  let R := fun t => ∑ x, ∑ y, (foldConv T k x y - D.fullKinetic x y) *
    inner ℝ (tangentSite D e x t) (tangentSite D e y t)
  have hp₁ (x : FineSites D) : PointJets 5 p (W * ((2 * 32 ^ 5) * J ^ 6))
      (fun t => ∑ z ∈ spinActionSites σ, k z * normalError D e x (x + T.proj z) t) := by
    have h := PointJets.finiteSum (spinActionSites σ) (fun z _ =>
      (jet_normal D e x (x + T.proj z) p (hread x) (hread (x + T.proj z))).smul (k z))
    refine h.weaken ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hmass (by positivity)
  have hr₁ (x : FineSites D) : PointJets 5 p (C * D.strength⁻¹ ^ 2 * (32 * J ^ 2))
      (fun t => ∑ y, (foldConv T k x y - D.fullKinetic x y) *
        inner ℝ (tangentSite D e x t) (tangentSite D e y t)) := by
    have hi y : PointJets 5 p (32 * J ^ 2)
        (fun t => inner ℝ (tangentSite D e x t) (tangentSite D e y t)) := by
      have hx : PointJets 5 p J (tangentSite D e x) := jet_tangent D e x p (hread x)
      have hy : PointJets 5 p J (tangentSite D e y) := jet_tangent D e y p (hread y)
      simpa only [pow_two, ← mul_assoc] using jet_inner hx hy
    have h := PointJets.finiteSum Finset.univ (fun y _ =>
      (hi y).smul (foldConv T k x y - D.fullKinetic x y))
    refine h.weaken ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (htail x) (by positivity)
  have hP := PointJets.finiteSum Finset.univ fun x _ => hp₁ x
  have hR := PointJets.finiteSum Finset.univ fun x _ => hr₁ x
  have he : δ = fun t => (D.strength / 2) • (P t + R t) := by
    funext t
    exact kinetic_delta_eq D e t hF hs hbpos
  rw [he]
  refine ((hP.add hR).smul (D.strength / 2)).weaken ?_
  have hcount := site_count D hs
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, abs_of_nonneg
    (div_nonneg hbpos.le (by norm_num : (0 : ℝ) ≤ 2))]
  have hc₁ : 0 ≤ W * ((2 * 32 ^ 5) * J ^ 6) := by positivity
  have hc₂ : 0 ≤ C * D.strength⁻¹ ^ 2 * (32 * J ^ 2) := by positivity
  let B := D.strength
  calc
    _ ≤ B * ((4 * (L : ℝ) ^ 2 * s ^ 80) * (W * ((2 * 32 ^ 5) * J ^ 6)) +
        (4 * (L : ℝ) ^ 2 * s ^ 80) * (C * B⁻¹ ^ 2 * (32 * J ^ 2))) := by
      exact mul_le_mul (by linarith) (add_le_add (mul_le_mul_of_nonneg_right hcount hc₁)
        (mul_le_mul_of_nonneg_right hcount hc₂)) (by positivity) hbpos.le
    _ = (4 * (L : ℝ) ^ 2) * B⁻¹ ^ 2 *
        (W * (2 * 32 ^ 5) * M ^ 6 * s ^ 428 + C * 32 * M ^ 2 * s ^ 196) := by
      dsimp only [J]
      rw [mul_pow, mul_pow, hg₆, mul_pow, mul_pow, hg₂]
      field_simp [B, hbpos.ne']
      ring
    _ ≤ _ := by
      have hpow : s ^ 196 ≤ s ^ 428 := pow_le_pow_right₀ hs (by omega)
      have hn : 0 ≤ C * 32 * M ^ 2 := by positivity
      have hadd : W * (2 * 32 ^ 5) * M ^ 6 * s ^ 428 + C * 32 * M ^ 2 * s ^ 196 ≤
          W * (2 * 32 ^ 5) * M ^ 6 * s ^ 428 + C * 32 * M ^ 2 * s ^ 428 :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hpow hn)
      exact (mul_le_mul_of_nonneg_left hadd
        (show 0 ≤ 4 * (L : ℝ) ^ 2 * B⁻¹ ^ 2 by positivity)).trans_eq (by dsimp [s, B]; ring)

theorem LiftFlatKinetic.proof : LiftFlatKinetic.Stmt := by
  intro n _ φ A F L _ _ σpoly Bpoly d _ _
  obtain ⟨A₀, b₁, hA₀, hb₁, hread⟩ := readSite_jets n 5
  obtain ⟨b₂, hb₂, hscale⟩ := box_threshold n
  obtain ⟨c, C, hc, hC, htail⟩ := folded_tail F
  obtain ⟨b₃, hb₃, htail'⟩ := tail_threshold hc
  let b₀ := max b₁ (max b₂ b₃)
  let W := 2 * max 1 F.upper
  let M := A₀ + 4 * Real.sqrt n
  let K := (4 * (L : ℝ) ^ 2) * (W * (2 * 32 ^ 5) * M ^ 6 + C * 32 * M ^ 2)
  have hW : 0 < W := by dsimp [W]; linarith [le_max_left 1 F.upper]
  have hM : 0 < M := by dsimp [M]; linarith [Real.sqrt_nonneg (n : ℝ)]
  have hL : 0 < (L : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨F.rate / 2, 1 + (n : ℝ) ^ 2 * Real.exp (2 * F.rate * L) * W,
    half_pos F.rate_pos, by positivity, 428, fun _ => ⟨2 * K, b₀, by positivity,
      hb₁.trans_le (le_max_left _ _), ?_⟩⟩
  intro D hb hD e
  obtain ⟨hg, hreg, hF, -⟩ := hD
  have h₁ : b₁ ≤ D.strength := (le_max_left _ _).trans hb
  have h₂ : b₂ ≤ D.strength := ((le_max_left _ _).trans (le_max_right b₁ _)).trans hb
  have h₃ : b₃ ≤ D.strength := ((le_max_right _ _).trans (le_max_right b₁ _)).trans hb
  obtain ⟨hs, hbc, hsmall⟩ := hscale D.strength h₂
  have hσ : 1 ≤ 1 + Real.log D.strength := by linarith
  have hbpos := (Real.exp_pos _).trans (hb₁.trans_le h₁)
  have hnoise : spinNoise D.strength ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr ((Real.one_le_exp (by norm_num)).trans
      (hb₁.le.trans h₁)))
  have hmass := kernel_abs_weighted hF hσ
  refine ⟨kineticQuartic D, fun x => ⟨quartic_degree D x,
    (quartic_bound D hg hreg hmass x).trans (le_add_of_nonneg_left zero_le_one)⟩, ?_⟩
  intro δ r
  let B := K * D.strength⁻¹ ^ 2 * Real.log D.strength ^ 428
  have hj (p : D.CommonCoords) (hp : p ∈ D.commonBox 58) : PointJets 5 p B δ :=
    kineticJets D e p hF hA₀ hW.le hC.le (hb₁.trans_le h₁) hs
      (fun x => jet_chord D e x p hp hA₀ hnoise hs hbc hsmall (hread L D h₁ e x p hp))
      ((Finset.sum_le_sum fun z _ => le_mul_of_one_le_left (abs_nonneg _)
        (Real.one_le_exp (mul_nonneg F.rate_pos.le
          (Real.sqrt_nonneg _ : 0 ≤ euclNorm z)))).trans hmass)
      (fun x => by
        simpa only [LiftStepData.fullKinetic, foldConv] using
          (htail ((liftAux L D.strength).per 0) D.form hF _ hσ x).trans
            (mul_le_mul_of_nonneg_left (htail' _ h₃) hC.le))
  let ℓ : D.CommonCoords →L[ℝ] D.CommonCoords :=
    (fst ℝ _ _).prod (0 : D.CommonCoords →L[ℝ] (D.InputCoord → ℝ))
  have hℓ : ‖ℓ‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one fun p => ?_
    change max ‖p.1‖ ‖(0 : D.InputCoord → ℝ)‖ ≤ 1 * max ‖p.1‖ ‖p.2‖
    simp [norm_nonneg]
  have hr p (hp : p ∈ D.commonBox 58) : PointJets 5 p (B + B) r := by
    have hbox : ℓ p ∈ D.commonBox 58 :=
      ⟨hp.1, by
        change ‖(0 : D.InputCoord → ℝ)‖ ≤ Real.log D.strength ^ (58 : ℝ)
        rw [norm_zero]
        exact Real.rpow_nonneg (zero_le_one.trans hs) _⟩
    exact (hj p hp).sub ((hj _ hbox).precomp ℓ hℓ)
  refine ⟨fun p hp => (hr p hp).smooth, fun p hp => (hr p hp).smooth.contDiffWithinAt, ?_⟩
  intro k hk p hp
  exact ((hr p hp).bound k hk).trans_eq (by dsimp [B]; ring)

end
end SigmaModel
