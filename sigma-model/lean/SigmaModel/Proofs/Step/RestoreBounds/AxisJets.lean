module

public import SigmaModel.Proofs.Tools.SpinJet.Relative
public import SigmaModel.Proofs.Step.ChangeBounds.Graph
public import SigmaModel.Proofs.Tools.JetLe.Algebra

/-! Axis-square compensation jets, L2121–L2126. -/

public section

namespace SigmaModel.RestoreBoundsAux

open Classical Tools LocSiteSums

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

/-- The tangential square is a quadratic chord expression on unit spins. -/
theorem tangent_sq_chord (a b : Sph n) :
    ‖tang (a : Amb n) (b : Amb n)‖ ^ 2 =
      ‖(b : Amb n) - a‖ ^ 2 - ‖(b : Amb n) - a‖ ^ 4 / 4 := by
  let c := inner ℝ (a : Amb n) (b : Amb n)
  have hc : inner ℝ (b : Amb n) (a : Amb n) = c := real_inner_comm _ _
  have h₁ : ‖tang (a : Amb n) (b : Amb n)‖ ^ 2 = 1 - c ^ 2 := by
    unfold tang
    rw [norm_sub_sq_real, real_inner_smul_right, hc, norm_smul, Real.norm_eq_abs]
    simp only [norm_eq_of_mem_sphere, mul_one, one_pow, sq_abs]
    ring
  have h₂ : ‖(b : Amb n) - a‖ ^ 2 = 2 - 2 * c := by
    rw [norm_sub_sq_real, hc]
    simp
    ring
  rw [h₁, show ‖(b : Amb n) - a‖ ^ 4 = (‖(b : Amb n) - a‖ ^ 2) ^ 2 by ring, h₂]
  ring

/-- The jet of a tangential square is quadratic in the common chord and generator scale. -/
theorem tangent_square_jet (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (G : Type) (V : Config G n) (x y : G) (w : ℝ),
      0 ≤ w → w ≤ 1 → ‖(V y : Amb n) - V x‖ ≤ w →
      JetAt 8 w (fun q => ‖tang (q x : Amb n) (q y : Amb n)‖ ^ 2) V (C * w ^ 2) := by
  obtain ⟨C, hC, hrel⟩ := relative_spin_bound n 8
  let J : ℝ := (2 : ℝ) ^ 8 * (9 : ℝ) ^ 16
  let D := J * (2 * C) ^ 2
  refine ⟨1 + D + J * D ^ 2 / 4, ?_, ?_⟩
  · have hD : 0 ≤ D := by dsimp [D, J]; positivity
    have hJ : 0 ≤ J := by dsimp [J]; positivity
    linarith [show 0 ≤ J * D ^ 2 / 4 by positivity]
  intro G V x y w hw hw1 hch
  have hx := hrel G V x (V x) w w hw hw1 le_rfl (by simpa using hw)
  have hy := hrel G V y (V x) w w hw hw1 le_rfl hch
  have hdiff := jetAt_sub hy hx
  have he : (fun q : Config G n => ((q y : Amb n) - V x) - ((q x : Amb n) - V x)) =
      fun q => (q y : Amb n) - q x := by funext q; abel
  rw [he] at hdiff
  have hsq := jetAt_inner hdiff hdiff
  simp only [real_inner_self_eq_norm_sq] at hsq
  have hsq' : JetAt 8 w (fun q : Config G n => ‖(q y : Amb n) - q x‖ ^ 2) V
      (D * w ^ 2) := by
    convert hsq using 1
    dsimp [D, J]
    ring
  have hp := jetAt_smul (jetAt_mul hsq' hsq') (1 / 4)
  have h := jetAt_sub hsq' hp
  have he' : (fun q : Config G n => ‖(q y : Amb n) - q x‖ ^ 2 -
      (1 / 4 : ℝ) • (‖(q y : Amb n) - q x‖ ^ 2 * ‖(q y : Amb n) - q x‖ ^ 2)) =
      fun q => ‖tang (q x : Amb n) (q y : Amb n)‖ ^ 2 := by
    funext q
    rw [tangent_sq_chord]
    simp only [smul_eq_mul]
    ring
  rw [he'] at h
  apply jetAt_mono h
  have hw4 : w ^ 4 ≤ w ^ 2 := pow_le_pow_of_le_one hw hw1 (by decide)
  have hD : 0 ≤ D := by dsimp [D, J]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  calc
    _ = D * w ^ 2 + J * D ^ 2 / 4 * w ^ 4 := by
      norm_num [J]
      ring
    _ ≤ (1 + D + J * D ^ 2 / 4) * w ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hw4 (show 0 ≤ J * D ^ 2 / 4 by positivity),
        sq_nonneg w]

private theorem distance_step (Y : Lattice) (μ : Fin 2) :
    Periods.plane.graphDist (Y + unitStep μ) Y ≤ 1 ∧
      Periods.plane.graphDist (Y - unitStep μ) Y ≤ 1 := by
  constructor
  · apply (ObsLoads.graphDist_le Periods.plane (z := -unitStep μ) (by
      change -unitStep μ = Y - (Y + unitStep μ)
      abel)).trans
    rw [ObsLoads.stepNorm_neg, ObsLoads.stepNorm_unit]
  · apply (ObsLoads.graphDist_le Periods.plane (z := unitStep μ) (by
      change unitStep μ = Y - (Y - unitStep μ)
      abel)).trans
    rw [ObsLoads.stepNorm_unit]

private theorem endpoint_weight (Y x : Lattice) (hx : Periods.plane.graphDist x Y ≤ 1) :
    (1 + (Periods.plane.graphDist x Y : ℝ)) ^ 8 ≤ 256 := by
  calc
    _ ≤ (1 + (1 : ℝ)) ^ 8 := by
      gcongr
      exact_mod_cast hx
    _ = _ := by norm_num

theorem axis_formula (μ : Fin 2) (Y : Lattice) (q : Config Lattice n) :
    axisSquare μ Y q =
      (‖tang (q Y : Amb n) (q (Y + unitStep μ) : Amb n)‖ ^ 2 +
        ‖tang (q Y : Amb n) (q (Y - unitStep μ) : Amb n)‖ ^ 2) / 4 := by
  unfold axisSquare tangAt
  have hn : toLattice (-step 0 0 μ) = -unitStep μ := by
    fin_cases μ <;> ext i <;> fin_cases i <;> rfl
  simp only [sub_eq_add_neg, Periods.extend, Periods.plane, AddMonoidHom.id_apply,
    toLattice_add, toLattice_toPlane, toLattice_step, hn]

/-- The unit-bond compensation is local on every graph containing its two bonds. -/
theorem axis_local (μ : Fin 2) (Y : Lattice) (E : Finset (EdgeOf Lattice))
    (h₁ : (Y, μ) ∈ E) (h₂ : (Y - unitStep μ, μ) ∈ E) :
    DependsOn (fun q : Config Lattice n => (axisSquare μ Y q : 𝕜))
      (Periods.plane.sites E : Set Lattice) := by
  let : DecidableEq Lattice := Classical.decEq Lattice
  have hY : Y ∈ Periods.plane.sites E :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst h₁)
  have hp : Y + unitStep μ ∈ Periods.plane.sites E :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem Periods.plane.tip h₁)
  have hm : Y - unitStep μ ∈ Periods.plane.sites E :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst h₂)
  intro q q' hq
  simp only [axis_formula, hq Y hY, hq _ hp, hq _ hm]

/-- The compensation is smooth for all rotations. -/
theorem axis_smooth (μ : Fin 2) (Y : Lattice) (q : Config Lattice n)
    (r m : ℕ) (A : Fin m → Lattice → Skew n) :
    ContDiffAt ℝ r (fun z => (axisSquare μ Y (rotateSpins A z q) : 𝕜)) 0 := by
  have hpair (x : Lattice) : ContDiff ℝ r (fun z =>
      ‖tang ((rotateSpins A z q Y : Sph n) : Amb n)
        (rotateSpins A z q x : Amb n)‖ ^ 2) := by
    simp only [← real_inner_self_eq_norm_sq, tang]
    have hf := rotation_spin_smooth (r := r) A q Y
    have hg := rotation_spin_smooth (r := r) A q x
    exact (hg.sub ((hf.inner ℝ hg).smul hf)).inner ℝ (hg.sub ((hf.inner ℝ hg).smul hf))
  simp only [axis_formula]
  let L : ℝ →L[ℝ] 𝕜 := RCLike.ofRealCLM
  exact L.contDiff.contDiffAt.comp 0 (((hpair _).add (hpair _)).div_const 4).contDiffAt

private theorem tangent_mixed_le {C : ℝ}
    (hC : ∀ (G : Type) (V : Config G n) (x y : G) (w : ℝ),
      0 ≤ w → w ≤ 1 → ‖(V y : Amb n) - V x‖ ≤ w →
      JetAt 8 w (fun q => ‖tang (q x : Amb n) (q y : Amb n)‖ ^ 2) V (C * w ^ 2))
    (Y x : Lattice) (q : Config Lattice n) (u : ℝ) (hu : 0 ≤ u) (hu1 : 256*u ≤ 1)
    (hx : Periods.plane.graphDist x Y ≤ 1) (hch : ‖(q x : Amb n) - q Y‖ ≤ 4*u)
    (m : ℕ) (hm : m ≤ 8) (A : Fin m → Lattice → Skew n)
    (hA : ∀ i x v, ‖Matrix.toEuclideanLin (A i x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
      u * (1 + (Periods.plane.graphDist x Y : ℝ)) ^ 8 * ‖v‖) :
    ‖iteratedFDeriv ℝ m (fun z => ‖tang (rotateSpins A z q Y : Amb n)
      (rotateSpins A z q x : Amb n)‖ ^ 2) 0 (fun i => Pi.single i 1)‖ ≤
      C * (256*u) ^ 2 := by
  let B : Fin m → Lattice → Skew n := fun i z => if z = x ∨ z = Y then A i z else 0
  have hB (i : Fin m) (z : Lattice) (v : Amb n) :
      ‖Matrix.toEuclideanLin (B i z : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ 256*u * ‖v‖ := by
    by_cases hz : z = x ∨ z = Y
    · simp only [B, hz, ite_true]
      apply (hA i z v).trans
      have hdist : Periods.plane.graphDist z Y ≤ 1 := by
        rcases hz with rfl | rfl
        · exact hx
        · simp [ObsLoads.graphDist_self]
      have hw := endpoint_weight Y z hdist
      calc
        _ ≤ u * 256 * ‖v‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hw hu) (norm_nonneg _)
        _ = _ := by ring
    · simp [B, hz]
      positivity
  have h := hC Lattice q Y x (256*u) (by positivity) hu1 (hch.trans (by linarith))
  have he : (fun z => ‖tang (rotateSpins A z q Y : Amb n)
      (rotateSpins A z q x : Amb n)‖ ^ 2) =
      fun z => ‖tang (rotateSpins B z q Y : Amb n)
        (rotateSpins B z q x : Amb n)‖ ^ 2 := by
    funext z
    simp [rotateSpins, B]
  rw [he]
  exact h.2 m hm B hB

/-- On the tested unit bonds the two-axis compensation costs a constant times u squared. -/
theorem axis_jet_bound (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (𝕜 : Type) [RCLike 𝕜] (μ : Fin 2) (Y : Lattice)
      (E : Finset (EdgeOf Lattice)) (u : ℝ), 0 ≤ u → 256*u ≤ 1 →
      (Y, μ) ∈ E → (Y - unitStep μ, μ) ∈ E →
      Periods.plane.JetLe 8 u Y E (fun q : Config Lattice n => (axisSquare μ Y q : 𝕜))
        (C * u ^ 2) := by
  obtain ⟨C, hC, hc⟩ := tangent_square_jet n
  refine ⟨9 * C * 256^2, by nlinarith, ?_⟩
  intro 𝕜 _ μ Y E u hu hu1 h₁ h₂
  refine ⟨fun _ => C * (256*u)^2, ?_, ?_⟩
  · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring_nf
    norm_num
  · intro m hm q hq A hA
    let f (x : Lattice) (z : Fin m → ℝ) :=
      ‖tang (rotateSpins A z q Y : Amb n) (rotateSpins A z q x : Amb n)‖ ^ 2
    have hp : ‖(q (Y + unitStep μ) : Amb n) - q Y‖ ≤ 4*u := (hq _ h₁).le
    have hn : ‖(q (Y - unitStep μ) : Amb n) - q Y‖ ≤ 4*u := by
      rw [norm_sub_rev]
      simpa [Periods.diff, Periods.tip, Periods.step, Periods.plane] using (hq _ h₂).le
    have hdist := distance_step Y μ
    have hf := tangent_mixed_le hc Y _ q u hu hu1 hdist.1 hp m hm A hA
    have hg := tangent_mixed_le hc Y _ q u hu hu1 hdist.2 hn m hm A hA
    have hsm (x : Lattice) : ContDiffAt ℝ m (f x) 0 := by
      simp only [f, ← real_inner_self_eq_norm_sq, tang]
      have h₀ := (rotation_spin_smooth (r := m) A q Y).contDiffAt (x := 0)
      have h₁ := (rotation_spin_smooth (r := m) A q x).contDiffAt (x := 0)
      exact (h₁.sub ((h₀.inner ℝ h₁).smul h₀)).inner ℝ (h₁.sub ((h₀.inner ℝ h₁).smul h₀))
    let L : ℝ →L[ℝ] 𝕜 := RCLike.ofRealCLM
    let F := f (Y + unitStep μ) + f (Y - unitStep μ)
    have hF : ContDiffAt ℝ m F 0 := (hsm (Y + unitStep μ)).add (hsm (Y - unitStep μ))
    have hFs : ContDiffAt ℝ m ((1/4 : ℝ) • F) 0 := hF.const_smul (1/4 : ℝ)
    have he : (fun z : Fin m → ℝ => (axisSquare μ Y (rotateSpins A z q) : 𝕜)) =
        L ∘ ((1/4 : ℝ) • F) := by
      funext z
      simp only [axis_formula, Function.comp_apply, L, RCLike.ofRealCLM_apply, Pi.smul_apply,
        smul_eq_mul, F, Pi.add_apply, f]
      congr 1
      ring
    rw [he, L.iteratedFDeriv_comp_left hFs le_rfl]
    change ‖L (iteratedFDeriv ℝ m ((1/4 : ℝ) • F) 0 _)‖ ≤ _
    simp only [L, RCLike.ofRealCLM_apply, RCLike.norm_ofReal]
    change ‖iteratedFDeriv ℝ m ((1/4 : ℝ) • F) 0 _‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply hF, smul_apply, norm_smul,
      Real.norm_of_nonneg (by norm_num : 0 ≤ (1/4 : ℝ))]
    rw [show F = f (Y + unitStep μ) + f (Y - unitStep μ) from rfl,
      iteratedFDeriv_add_apply (hsm _) (hsm _), add_apply]
    have hb := (norm_add_le _ _).trans (add_le_add hf hg)
    nlinarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ (1/4 : ℝ) by norm_num),
      mul_nonneg (show 0 ≤ C by linarith) (sq_nonneg (256*u))]

end SigmaModel.RestoreBoundsAux
