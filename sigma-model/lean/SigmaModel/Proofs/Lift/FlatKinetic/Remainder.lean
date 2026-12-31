module

public import SigmaModel.Statements.Lift.FlatParts
import SigmaModel.Proofs.Lift.FlatKinetic.ChartJets
import SigmaModel.Proofs.Lift.FlatKinetic.RotationJets
import SigmaModel.Proofs.Lift.FlatKinetic.JetBounds
import SigmaModel.Proofs.Lift.Chart.Scales

/-!
# `LiftFlatRemainder`

The scaled Spin remainder in L3259–L3260 and L3280–L3285 contributes to the
error in L3892–L3894 with zero quartic coefficient.
-/

public section

open ContinuousLinearMap Filter

namespace SigmaModel

open LiftFlatProof

noncomputable section

private theorem patch_card_le {σ : ℝ} (hσ : 1 ≤ σ) :
    (Fintype.card (spinActionPatch σ 0) : ℝ) ≤ 25 * σ ^ 12 := by
  let c := ⌈σ ^ 6⌉₊
  have hc : (c : ℝ) ≤ 2 * σ ^ 6 :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ σ ^ 6)).le.trans
      (by linarith [one_le_pow₀ hσ (n := 6)])
  have hcard : Fintype.card (spinActionPatch σ 0) = (2 * c + 1) ^ 2 := by
    rw [Fintype.card_coe, spinActionPatch, spinWindow, Fintype.card_piFinset]
    change (∏ i : Fin 2, (Finset.Icc ((0 : Lattice) i - (c : ℤ)) ((0 : Lattice) i + c)).card) = _
    have he (i : Fin 2) :
        (Finset.Icc ((0 : Lattice) i - (c : ℤ)) ((0 : Lattice) i + c)).card = 2 * c + 1 := by
      rw [Int.card_Icc]
      simp only [Pi.zero_apply, zero_sub, zero_add]
      omega
    simp only [he, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hcard]
  push_cast
  have hh : 2 * (c : ℝ) + 1 ≤ 5 * σ ^ 6 := by
    linarith [one_le_pow₀ hσ (n := 6)]
  exact (pow_le_pow_left₀ (by positivity) hh 2).trans_eq (by ring)

private theorem aux_sites {L : ℕ} [NeZero L] {b : ℝ} (hs : 1 ≤ Real.log b) :
    (Fintype.card ((liftAux L b).Grp 0) : ℝ) ≤ (4 * (L : ℝ) ^ 2) * Real.log b ^ 80 := by
  simpa only [LiftChart.Coord, Fintype.card_prod, Fintype.card_fin, Nat.cast_one, mul_one] using
    LiftChartBounds.aux_card_le 1 L hs

private theorem patch_jets {E S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype S] [DecidableEq S] {n : ℕ} {p : E} (Q : E → S → Amb n)
    (F : (S → Amb n) → ℝ) (hF : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) F)
    {A g N P : ℝ} (hA : 1 ≤ A) (hg : 0 < g) (hg' : g ≤ 1)
    (hN : 0 ≤ N) (hP : 1 ≤ P) (hsize : (Fintype.card (S × Bg.RotPlane n) : ℝ) *
      ((2 : ℝ) ^ 10 * A ^ 2) ≤ P)
    (hq : ∀ i, ContDiffAt ℝ 5 (fun t => Q t i) p ∧
      ∀ k ≤ 5, ‖iteratedFDeriv ℝ k (fun t => Q t i) p‖ ≤ A * g ^ k)
    (hunit : ∀ t i, ‖Q t i‖ = 1)
    (hw : ∀ w : LocWord S n, w.IsUnit → w.length ≤ 5 →
      ‖Bg.rotWord w F (Q p)‖ ≤ N / g ^ w.length) :
    PointJets 5 p (N * P ^ 5) (F ∘ Q) := by
  have hlocal : ContDiffAt ℝ 5 F (Q p) := (hF.of_le (by simp)).contDiffAt
  refine ⟨hlocal.comp p (contDiffAt_pi.mpr fun i => (hq i).1), fun j hj => ?_⟩
  have h := rotation_pullback Q F 5 hA hg hg' hN hP hsize (fun i => (hq i).1) hF hunit
    (fun i => (hq i).2) hw j hj
  exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hP hj) hN)

private theorem remainder_jet {n L : ℕ} [NeZero L] (D : LiftStepData n L)
    {A J : ℝ} (hA : 1 ≤ A) (hJ : 1 ≤ J) (d : ℕ)
    {e : Sph n} {p : D.CommonCoords}
    (hb : Real.exp 1 < D.strength) (hs : 1 ≤ Real.log D.strength)
    (hQ : ∀ x, ContDiffAt ℝ 5 (D.readSite e x) p ∧
      ∀ k ≤ 5, ‖iteratedFDeriv ℝ k (D.readSite e x) p‖ ≤ A * spinNoise D.strength ^ k)
    (hR : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) D.remainder)
    (hword : ∀ q (w : LocWord (spinActionPatch (1 + Real.log D.strength) 0) n),
      w.IsUnit → w.length ≤ 5 →
      spinNoise D.strength ^ w.length * |Bg.rotWord w D.remainder (Bg.ambientConfig q)| ≤
        J * spinNoise D.strength ^ 6 * (1 + Real.log D.strength) ^ d) :
    let f := fun t : D.CommonCoords =>
      LiftActionPart.value D .remainder (D.commonRead e t).1 (D.commonRead e t).2
    let M := 1 + 25 * (Fintype.card (Bg.RotPlane n) : ℝ) * (2 : ℝ) ^ 10 * A ^ 2
    PointJets 5 p
      ((4 * (L : ℝ) ^ 2 * J * M ^ 5 * (2 : ℝ) ^ (d + 60)) *
        D.strength⁻¹ ^ 2 * Real.log D.strength ^ (80 + d + 60)) f := by
  classical
  intro f M
  let T := (liftAux L D.strength).per 0
  let g := spinNoise D.strength
  let s := Real.log D.strength
  let σ := 1 + s
  let S := spinActionPatch σ 0
  let N := J * g ^ 6 * σ ^ d
  let P := M * σ ^ 12
  have hσ : 1 ≤ σ := by dsimp [σ, s]; linarith
  have hσ' : σ ≤ 2 * s := by dsimp [σ, s]; linarith
  have hb₁ : 1 ≤ D.strength := (Real.one_le_exp (by norm_num)).trans hb.le
  have hb₀ : 0 < D.strength := zero_lt_one.trans_le hb₁
  have hg : 0 < g := inv_pos.mpr (Real.sqrt_pos.mpr hb₀)
  have hg' : g ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hb₁)
  have hg₂ : g ^ 2 = D.strength⁻¹ := by dsimp [g, spinNoise]; rw [inv_pow, Real.sq_sqrt hb₀.le]
  have hg₆ : g ^ 6 ≤ D.strength⁻¹ ^ 2 := by
    calc
      _ = (g ^ 2) ^ 2 * g ^ 2 := by ring
      _ ≤ (g ^ 2) ^ 2 := mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ hg.le hg')
      _ = _ := by rw [hg₂]
  have hM : 1 ≤ M := by dsimp [M]; exact le_add_of_nonneg_right (by positivity)
  have hP : 1 ≤ P := one_le_mul_of_one_le_of_one_le hM (one_le_pow₀ hσ)
  have hsize : (Fintype.card (S × Bg.RotPlane n) : ℝ) * ((2 : ℝ) ^ 10 * A ^ 2) ≤ P := by
    rw [Fintype.card_prod, Nat.cast_mul]
    calc
      _ ≤ (25 * σ ^ 12 * Fintype.card (Bg.RotPlane n)) * (2 ^ 10 * A ^ 2) := by
        gcongr
        exact patch_card_le hσ
      _ ≤ P := by
        dsimp [P, M]
        nlinarith only [pow_nonneg (zero_le_one.trans hσ) 12]
  let Q := fun x (t : D.CommonCoords) (i : S) => D.readSite e (T.proj (T.lift x + i.1)) t
  have hj (x : (liftAux L D.strength).Grp 0) :
      PointJets 5 p (N * P ^ 5) (D.remainder ∘ Q x) := by
    apply patch_jets (Q x) D.remainder hR hA hg hg' (by positivity : 0 ≤ N) hP hsize
    · exact fun i => hQ (T.proj (T.lift x + i.1))
    · intro t i
      exact mem_sphere_zero_iff_norm.mp ((D.commonRead e t).1 _).property
    · intro w hw hw'
      let q : Config S n := fun i => (D.commonRead e p).1 (T.proj (T.lift x + i.1))
      apply (le_div_iff₀ (pow_pos hg _)).mpr
      rw [mul_comm, Real.norm_eq_abs]
      exact hword q w hw hw'
  have h := PointJets.finiteSum Finset.univ (fun x _ => hj x)
  change PointJets 5 p _ (fun t => ∑ x, (D.remainder ∘ Q x) t)
  refine h.weaken ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (aux_sites hs) (by positivity)).trans ?_
  change (4 * (L : ℝ) ^ 2 * s ^ 80) * (N * P ^ 5) ≤ _
  dsimp only [N, P]
  rw [mul_pow, ← pow_mul]
  calc
    _ = (4 * (L : ℝ) ^ 2) * J * M ^ 5 * g ^ 6 * σ ^ (d + 60) * s ^ 80 := by
      rw [pow_add]
      ring
    _ ≤ (4 * (L : ℝ) ^ 2) * J * M ^ 5 * D.strength⁻¹ ^ 2 * (2 * s) ^ (d + 60) * s ^ 80 :=
      by gcongr
    _ = _ := by rw [mul_pow, pow_add s (80 + d), pow_add s 80, pow_add s d]; ring

theorem LiftFlatRemainder.proof : LiftFlatRemainder.Stmt := by
  intro n _ φ A F L _ _ σpoly Bpoly d _ _
  obtain ⟨A₀, b₀, hA₀, hb₀, hread⟩ := readSite_jets n 5
  let M := 1 + 25 * (Fintype.card (Bg.RotPlane n) : ℝ) * (2 : ℝ) ^ 10 * A₀ ^ 2
  refine ⟨1, 1, by norm_num, by norm_num, 80 + d 6 + 60, fun Cjet => ?_⟩
  let J := max 1 (Cjet 6)
  let K := 4 * (L : ℝ) ^ 2 * J * M ^ 5 * (2 : ℝ) ^ (d 6 + 60)
  have hK : 0 < K := by
    have : 0 < (L : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
    have : 0 < J := zero_lt_one.trans_le (le_max_left _ _)
    have : 0 < M := by dsimp [M]; positivity
    dsimp [K]
    positivity
  refine ⟨2 * K, b₀, by positivity, hb₀, fun D hb hD e => ?_⟩
  have hlog : 1 ≤ Real.log D.strength := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) (hb₀.le.trans hb)
  have hs : 0 < D.strength := (Real.exp_pos _).trans (hb₀.trans_le hb)
  let f := fun t : D.CommonCoords =>
    LiftActionPart.value D .remainder (D.commonRead e t).1 (D.commonRead e t).2
  let C := K * D.strength⁻¹ ^ 2 * Real.log D.strength ^ (80 + d 6 + 60)
  have hf (p) (hp : p ∈ D.commonBox 58) : PointJets 5 p C f := by
    obtain ⟨-, -, -, -, -, -, hR, -, hwords⟩ := hD
    exact remainder_jet D hA₀ (le_max_left _ _) (d 6) (hb₀.trans_le hb) hlog
      (fun x => hread L D hb e x p hp) hR (fun q w hw hw' =>
        ((hwords q w hw).2 (hw'.trans (by omega))).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (by unfold spinNoise; positivity))
            (by positivity)))
  let ℓ : D.CommonCoords →L[ℝ] D.CommonCoords :=
    (fst ℝ _ _).prod (0 : D.CommonCoords →L[ℝ] (D.InputCoord → ℝ))
  have hℓ : ‖ℓ‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one fun p => ?_
    change max ‖p.1‖ ‖(0 : D.InputCoord → ℝ)‖ ≤ 1 * max ‖p.1‖ ‖p.2‖
    simp [norm_nonneg]
  have hbox p (hp : p ∈ D.commonBox 58) : ℓ p ∈ D.commonBox 58 :=
    ⟨hp.1, by
      change ‖(0 : D.InputCoord → ℝ)‖ ≤ Real.log D.strength ^ (58 : ℝ)
      rw [norm_zero]
      exact Real.rpow_nonneg (zero_le_one.trans hlog) _⟩
  have hcd p (hp : p ∈ D.commonBox 58) : PointJets 5 p (C + C) (fun t => f t - f (ℓ t)) :=
    (hf p hp).sub ((hf _ (hbox p hp)).precomp ℓ hℓ)
  refine ⟨fun _ => 0, fun x => by simp [liftPolyNorm], ?_⟩
  simp only [LiftActionPart.quadratic, LiftStepData.evalCommon, map_zero,
    Finset.sum_const_zero, mul_zero, sub_zero]
  change (∀ p ∈ D.commonBox 58, ContDiffAt ℝ 5 (fun t => f t - f (ℓ t)) p) ∧
    LiftJetLe 5 (D.commonBox 58) _ (fun t => f t - f (ℓ t))
  refine ⟨fun p hp => (hcd p hp).smooth, fun p hp => (hcd p hp).smooth.contDiffWithinAt, ?_⟩
  intro k hk p hp
  exact ((hcd p hp).bound k hk).trans_eq (by dsimp [C]; ring)

end
end SigmaModel
