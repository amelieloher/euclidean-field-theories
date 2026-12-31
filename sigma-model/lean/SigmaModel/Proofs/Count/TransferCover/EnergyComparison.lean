module

public import SigmaModel.Proofs.Count.TransferCover.KineticSum
public import SigmaModel.Proofs.Count.TransferCover.FiberDifference
public import SigmaModel.Proofs.Count.TransferCover.AffineChord
public import SigmaModel.Proofs.Count.TransferCover.SecondDerivative
public import SigmaModel.Proofs.Step.BulkTests.AngleJet

/-! Absolute comparisons of the raw energy values and affine tests
(L7005–L7015, L7023–L7027). -/

public section

namespace SigmaModel.CountTransferCover

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

abbrev EnergyTriple := EdgeOf Lattice × EdgeOf Lattice × EdgeOf Lattice
abbrev EnergyKey := Finset Lattice × Finset (EdgeOf Lattice)

/-- The support and graph key of a raw energy triple. -/
@[expose] noncomputable def energyKey (R : Restoration 𝕜 n) (Y : Lattice)
    (l : EnergyTriple) : EnergyKey :=
  (Periods.plane.sites (R.squareGraph Y l.2.1 l.2.2), R.squareGraph Y l.2.1 l.2.2)

theorem energyKey_eq (R S : Restoration 𝕜 n) (hs : R.sym = S.sym) (Y : Lattice)
    (l : EnergyTriple) : energyKey R Y l = energyKey S Y l := by
  simp only [energyKey, Restoration.squareGraph, Restoration.graph, hs]

/-- The literal raw energy family is the grouping of its triples by keys. -/
theorem energyRaw_grouped (R : Restoration 𝕜 n) (Y : Lattice) (k : EnergyKey)
    (V : Config Lattice n) :
    R.energyRaw Y k.1 k.2 V =
      ∑' l : EnergyTriple, if energyKey R Y l = k then
        (R.squareAvg Y l.1 l.2.1 l.2.2 V : 𝕜) else 0 := by
  classical
  unfold Restoration.energyRaw
  rw [RCLike.ofReal_tsum]
  apply tsum_congr
  intro l
  have he : (Periods.plane.sites k.2 = k.1 ∧ R.squareGraph Y l.2.1 l.2.2 = k.2) ↔
      energyKey R Y l = k := by
    constructor
    · rintro ⟨h₁, h₂⟩
      exact Prod.ext (by simp only [energyKey, h₂]; exact h₁) h₂
    · intro h
      have h₁ : Periods.plane.sites (R.squareGraph Y l.2.1 l.2.2) = k.1 :=
        congrArg Prod.fst h
      have h₂ : R.squareGraph Y l.2.1 l.2.2 = k.2 := congrArg Prod.snd h
      rw [h₂] at h₁
      exact ⟨h₁, h₂⟩
  by_cases hk : energyKey R Y l = k
  · simp [hk, he.mpr hk]
  · have hh : ¬ (Periods.plane.sites k.2 = k.1 ∧ R.squareGraph Y l.2.1 l.2.2 = k.2) :=
      fun h => hk (he.mp h)
    rw [ite_eq_right hh, ite_eq_right hk]
    simp

/-- Every ungrouped raw energy row is absolutely summable, uniformly over
the configuration. -/
theorem squareAvg_summable (R : Restoration 𝕜 n) (Y : Lattice) (V : Config Lattice n)
    (B : ℝ) (hB : 0 ≤ B) (h : ∀ e, Summable fun f => ‖rootRow R e f‖)
    (hb : ∀ e, (∑' f, ‖rootRow R e f‖) ≤ B) :
    (Summable fun l : EnergyTriple => ‖R.squareAvg Y l.1 l.2.1 l.2.2 V‖) ∧
      (∑' l : EnergyTriple, ‖R.squareAvg Y l.1 l.2.1 l.2.2 V‖) ≤
        8 * (|R.geom.c₀| + B ^ 2) := by
  classical
  let w := fun e => 2 * coarseEndWeight Periods.plane e Y
  let diag (e : EdgeOf Lattice) (p : EdgeOf Lattice × EdgeOf Lattice) :=
    if p = (e, e) then |R.geom.c₀| else 0
  let prod (e : EdgeOf Lattice) (p : EdgeOf Lattice × EdgeOf Lattice) :=
    ‖rootRow R e p.1‖ * ‖rootRow R e p.2‖
  let a (e : EdgeOf Lattice) (p : EdgeOf Lattice × EdgeOf Lattice) :=
    diag e p + prod e p
  have hw0 (e : EdgeOf Lattice) : 0 ≤ w e := by
    unfold w coarseEndWeight
    split_ifs <;> norm_num
  have hd0 (e : EdgeOf Lattice) (p : EdgeOf Lattice × EdgeOf Lattice) : 0 ≤ diag e p := by
    unfold diag
    split_ifs <;> positivity
  have hd (e : EdgeOf Lattice) : Summable (diag e) := by
    apply summable_of_ne_finset_zero (s := {(e,e)})
    intro p hp
    have hp' : p ≠ (e, e) := by simpa using hp
    simp [diag, hp']
  have hdb (e : EdgeOf Lattice) : (∑' p, diag e p) = |R.geom.c₀| := by
    rw [tsum_eq_sum (s := {(e,e)}) (fun p hp => by
      have hp' : p ≠ (e, e) := by simpa using hp
      simp [diag, hp'])]
    simp [diag]
  have hp (e : EdgeOf Lattice) : Summable (prod e) :=
    (h e).mul_of_nonneg (h e) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hpb (e : EdgeOf Lattice) : (∑' p, prod e p) ≤ B ^ 2 := by
    rw [(hp e).tsum_prod]
    simp only [prod, (h e).tsum_mul_left, (h e).tsum_mul_right]
    rw [pow_two]
    exact mul_le_mul (hb e) (hb e) (tsum_nonneg fun _ => norm_nonneg _) hB
  have ha0 (e : EdgeOf Lattice) (p : EdgeOf Lattice × EdgeOf Lattice) : 0 ≤ a e p :=
    add_nonneg (hd0 _ _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have ha (e : EdgeOf Lattice) : Summable (a e) := (hd e).add (hp e)
  have hab (e : EdgeOf Lattice) : (∑' p, a e p) ≤ |R.geom.c₀| + B ^ 2 := by
    change (∑' p, (diag e p + prod e p)) ≤ _
    rw [(hd e).tsum_add (hp e), hdb]
    exact add_le_add le_rfl (hpb e)
  obtain ⟨hw, hwb⟩ := coarseEndWeight_row_bound Periods.plane Y
  have hww : Summable w := hw.mul_left 2
  have hws : (∑' e, w e) ≤ 8 := by
    dsimp [w]
    rw [hw.tsum_mul_left]
    linarith
  obtain ⟨hW, hWb⟩ := tsum_weighted_rows_le w a hww hw0 ha0 ha
    (|R.geom.c₀| + B ^ 2) (by positivity) hab
  have hdom (l : EnergyTriple) :
      ‖R.squareAvg Y l.1 l.2.1 l.2.2 V‖ ≤ w l.1 * a l.1 l.2 := by
    simpa [w, a, diag, prod, rootRow, Real.norm_eq_abs, abs_mul, Prod.ext_iff] using
      R.squareAvg_abs_le Y l.1 l.2.1 l.2.2 V
  have hm := hW.of_nonneg_of_le (fun _ => norm_nonneg _) hdom
  exact ⟨hm, (hm.tsum_le_tsum hdom hW).trans
    (hWb.trans (mul_le_mul_of_nonneg_right hws (by positivity)))⟩

/-- Grouping the absolute energy contributions gives an anchor-row bound
for the literal raw energy coefficients. -/
theorem energyRaw_abs_sum_le (R : Restoration 𝕜 n) (Y : Lattice) (V : Config Lattice n)
    (B : ℝ) (hB : 0 ≤ B) (h : ∀ e, Summable fun f => ‖rootRow R e f‖)
    (hb : ∀ e, (∑' f, ‖rootRow R e f‖) ≤ B) :
    (Summable fun k : EnergyKey => ‖R.energyRaw Y k.1 k.2 V‖) ∧
      (∑' k : EnergyKey, ‖R.energyRaw Y k.1 k.2 V‖) ≤
        8 * (|R.geom.c₀| + B ^ 2) := by
  classical
  let f : EnergyTriple → 𝕜 := fun l => (R.squareAvg Y l.1 l.2.1 l.2.2 V : 𝕜)
  obtain ⟨hF, hFb⟩ := squareAvg_summable R Y V B hB h hb
  have hf : Summable fun l => ‖f l‖ := by
    simpa only [f, RCLike.norm_ofReal, Real.norm_eq_abs] using hF
  have hsum := tsum_norm_grouped_sub_le (energyKey R Y) f (fun _ => (0 : 𝕜)) hf (by simp)
  have he (k : EnergyKey) :
      (∑' l, if energyKey R Y l = k then f l else 0) = R.energyRaw Y k.1 k.2 V :=
    (energyRaw_grouped R Y k V).symm
  have hh : (∑' l, ‖f l‖) ≤ 8 * (|R.geom.c₀| + B ^ 2) := by
    simpa only [f, RCLike.norm_ofReal, Real.norm_eq_abs] using hFb
  simp only [ite_self, tsum_zero, sub_zero, he] at hsum
  exact ⟨hsum.1, hsum.2.trans hh⟩

/-- The raw energy row difference at any configuration is controlled by
the absolute root difference mass. -/
theorem energyRaw_diff_sum_le (R S : Restoration 𝕜 n) (hs : R.sym = S.sym)
    (hc : R.geom.c₀ = S.geom.c₀) (Y : Lattice) (V : Config Lattice n)
    (B t : ℝ) (hB : 0 ≤ B) (ht : 0 ≤ t)
    (hF : ∀ e, Summable fun f => ‖rootRow R e f‖)
    (hFb : ∀ e, (∑' f, ‖rootRow R e f‖) ≤ B)
    (hG : ∀ e, Summable fun f => ‖rootRow S e f‖)
    (hGb : ∀ e, (∑' f, ‖rootRow S e f‖) ≤ B)
    (hD : ∀ e, (∑' f, ‖rootRow R e f - rootRow S e f‖) ≤ t) :
    (Summable fun k : EnergyKey => ‖R.energyRaw Y k.1 k.2 V - S.energyRaw Y k.1 k.2 V‖) ∧
      (∑' k : EnergyKey, ‖R.energyRaw Y k.1 k.2 V - S.energyRaw Y k.1 k.2 V‖) ≤ 16 * B * t := by
  classical
  let f : EnergyTriple → 𝕜 := fun l => (R.squareAvg Y l.1 l.2.1 l.2.2 V : 𝕜)
  let g : EnergyTriple → 𝕜 := fun l => (S.squareAvg Y l.1 l.2.1 l.2.2 V : 𝕜)
  have hf : Summable fun l => ‖f l‖ := by
    simpa only [f, RCLike.norm_ofReal, Real.norm_eq_abs] using
      (squareAvg_summable R Y V B hB hF hFb).1
  have hg : Summable fun l => ‖g l‖ := by
    simpa only [g, RCLike.norm_ofReal, Real.norm_eq_abs] using
      (squareAvg_summable S Y V B hB hG hGb).1
  obtain ⟨hW, hWb⟩ := rootDifferenceMass_sum_le R S Y B t hB ht hF hFb hG hGb hD
  have hdom (l : EnergyTriple) : ‖f l - g l‖ ≤ rootDifferenceMass R S Y l := by
    have hd (γ : Bool × Bool × Bool) (e : EdgeOf Lattice) :
        ‖Periods.plane.diff (Restoration.turned γ Y V) e‖ ≤ 2 := by
      unfold Periods.diff
      simpa [one_add_one_eq_two] using norm_sub_le
        (Restoration.turned γ Y V (Periods.plane.tip e) : Amb n)
        (Restoration.turned γ Y V e.1 : Amb n)
    have hh := R.squareAvg_sub_le_of_chords S hs hc Y l.1 l.2.1 l.2.2 V
      2 2 (by norm_num) (by norm_num) (fun γ _ => hd γ _) (fun γ _ => hd γ _)
    have he : coarseEndWeight Periods.plane l.1 Y / 2 *
        |R.geom.edge R.lvl (toPlane (l.2.1.1 - l.1.1)) l.1.2 l.2.1.2 *
          R.geom.edge R.lvl (toPlane (l.2.2.1 - l.1.1)) l.1.2 l.2.2.2 -
          S.geom.edge S.lvl (toPlane (l.2.1.1 - l.1.1)) l.1.2 l.2.1.2 *
          S.geom.edge S.lvl (toPlane (l.2.2.1 - l.1.1)) l.1.2 l.2.2.2| *
          ((2 : ℝ) * 2) = rootDifferenceMass R S Y l := by
      simp only [rootDifferenceMass, rootRow, Real.norm_eq_abs]
      ring
    rw [he] at hh
    simpa only [f, g, ← RCLike.ofReal_sub, RCLike.norm_ofReal] using hh
  have hm := hW.of_nonneg_of_le (fun _ => norm_nonneg _) hdom
  have hsum := tsum_norm_grouped_sub_le (energyKey R Y) f g hf hg
  have hF' (k : EnergyKey) :
      (∑' l, if energyKey R Y l = k then f l else 0) = R.energyRaw Y k.1 k.2 V :=
    (energyRaw_grouped R Y k V).symm
  have hG' (k : EnergyKey) :
      (∑' l, if energyKey R Y l = k then g l else 0) = S.energyRaw Y k.1 k.2 V := by
    simpa only [energyKey_eq R S hs Y, g] using (energyRaw_grouped S Y k V).symm
  simp only [hF', hG'] at hsum
  exact ⟨hsum.1, hsum.2.trans ((hm.tsum_le_tsum hdom hW).trans hWb)⟩

/-- The second affine derivative of each grouped energy difference has
the same absolute root majorant, up to the factor two from Taylor's
formula. -/
theorem energyRaw_affine_diff_sum_le (R S : Restoration 𝕜 n) (hs : R.sym = S.sym)
    (hc : R.geom.c₀ = S.geom.c₀) (Y : Lattice) (μ : Fin 2)
    {e v : Amb n} (h : IsFrame e v)
    (B t : ℝ) (hB : 0 ≤ B) (ht : 0 ≤ t)
    (hF : ∀ e, Summable fun f => ‖rootRow R e f‖)
    (hFb : ∀ e, (∑' f, ‖rootRow R e f‖) ≤ B)
    (hG : ∀ e, Summable fun f => ‖rootRow S e f‖)
    (hGb : ∀ e, (∑' f, ‖rootRow S e f‖) ≤ B)
    (hD : ∀ e, (∑' f, ‖rootRow R e f - rootRow S e f‖) ≤ t) :
    let q : ℝ → Config Lattice n := fun τ x => tilt h (τ * (x μ - Y μ : ℤ))
    let f (k : EnergyKey) (τ : ℝ) := R.energyRaw Y k.1 k.2 (q τ)
    let g (k : EnergyKey) (τ : ℝ) := S.energyRaw Y k.1 k.2 (q τ)
    (∀ k, ContDiffAt ℝ 2 (f k) 0) → (∀ k, ContDiffAt ℝ 2 (g k) 0) →
    (Summable fun k => ‖iteratedDeriv 2 (f k) 0 - iteratedDeriv 2 (g k) 0‖) ∧
      (∑' k, ‖iteratedDeriv 2 (f k) 0 - iteratedDeriv 2 (g k) 0‖) ≤ 32 * B * t := by
  classical
  intro q f g hsf hsg
  let mass := rootDifferenceMass R S Y
  let key := energyKey R Y
  obtain ⟨hm, hmb⟩ := rootDifferenceMass_sum_le R S Y B t hB ht hF hFb hG hGb hD
  have hm0 (l : EnergyTriple) : 0 ≤ mass l := rootDifferenceMass_nonneg _ _ _ _
  let a (k : EnergyKey) (l : EnergyTriple) := if key l = k then mass l else 0
  let b (k : EnergyKey) := ∑' l, a k l
  have ha0 (k : EnergyKey) (l : EnergyTriple) : 0 ≤ a k l := by
    unfold a
    split_ifs <;> simp [hm0]
  have ha (k : EnergyKey) : Summable (a k) :=
    hm.of_nonneg_of_le (ha0 k) (fun l => by
      unfold a
      split_ifs
      · exact le_rfl
      · exact hm0 l)
  have hb0 (k : EnergyKey) : 0 ≤ b k := tsum_nonneg (ha0 k)
  have hmn : Summable fun l => ‖mass l‖ := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hm0 _)] using hm
  have hsum := tsum_norm_grouped_sub_le key mass (fun _ => (0 : ℝ)) hmn (by simp)
  have heq (k : EnergyKey) : ‖∑' l, (if key l = k then mass l else 0)‖ = b k :=
    abs_of_nonneg (hb0 k)
  simp only [ite_self, tsum_zero, sub_zero, heq] at hsum
  have hb : Summable b := hsum.1
  have hbb : (∑' k, b k) ≤ 16 * B * t := by
    exact (by simpa only [Real.norm_eq_abs, abs_of_nonneg (hm0 _)] using hsum.2 :
      (∑' k, b k) ≤ ∑' l, mass l).trans hmb
  have hquad (k : EnergyKey) (τ : ℝ) : ‖f k τ - g k τ‖ ≤ b k * τ ^ 2 := by
    let F : EnergyTriple → 𝕜 := fun l => (R.squareAvg Y l.1 l.2.1 l.2.2 (q τ) : 𝕜)
    let G : EnergyTriple → 𝕜 := fun l => (S.squareAvg Y l.1 l.2.1 l.2.2 (q τ) : 𝕜)
    have hF' : Summable fun l => ‖F l‖ := by
      simpa only [F, RCLike.norm_ofReal, Real.norm_eq_abs] using
        (squareAvg_summable R Y (q τ) B hB hF hFb).1
    have hG' : Summable fun l => ‖G l‖ := by
      simpa only [G, RCLike.norm_ofReal, Real.norm_eq_abs] using
        (squareAvg_summable S Y (q τ) B hB hG hGb).1
    have hGroup := norm_grouped_sub_le key F G hF' hG' k
    have hFg : (∑' l, if key l = k then F l else 0) = f k τ :=
      (energyRaw_grouped R Y k (q τ)).symm
    have hGg : (∑' l, if key l = k then G l else 0) = g k τ := by
      simpa only [key, energyKey_eq R S hs Y, G] using (energyRaw_grouped S Y k (q τ)).symm
    have hterm (l : EnergyTriple) : ‖F l - G l‖ ≤ mass l * τ ^ 2 := by
      have hh := R.squareAvg_sub_le_of_chords S hs hc Y l.1 l.2.1 l.2.2 (q τ)
        (2 * |τ|) (2 * |τ|) (by positivity) (by positivity)
        (fun γ _ => turned_affine_chord_le h Y μ γ l.2.1 τ)
        (fun γ _ => turned_affine_chord_le h Y μ γ l.2.2 τ)
      have he : coarseEndWeight Periods.plane l.1 Y / 2 *
          |R.geom.edge R.lvl (toPlane (l.2.1.1 - l.1.1)) l.1.2 l.2.1.2 *
            R.geom.edge R.lvl (toPlane (l.2.2.1 - l.1.1)) l.1.2 l.2.2.2 -
            S.geom.edge S.lvl (toPlane (l.2.1.1 - l.1.1)) l.1.2 l.2.1.2 *
            S.geom.edge S.lvl (toPlane (l.2.2.1 - l.1.1)) l.1.2 l.2.2.2| *
            (2 * |τ| * (2 * |τ|)) = mass l * τ ^ 2 := by
        simp only [mass, rootDifferenceMass, rootRow, Real.norm_eq_abs]
        rw [← sq_abs τ]
        ring
      rw [he] at hh
      simpa only [F, G, ← RCLike.ofReal_sub, RCLike.norm_ofReal] using hh
    let d (l : EnergyTriple) := if key l = k then ‖F l - G l‖ else 0
    have hd (l : EnergyTriple) : 0 ≤ d l := by unfold d; split_ifs <;> positivity
    have hdle (l : EnergyTriple) : d l ≤ a k l * τ ^ 2 := by
      unfold d a
      split_ifs <;> simp_all only [zero_mul, le_refl]
    have hda := (ha k).mul_right (τ ^ 2)
    have hds := hda.of_nonneg_of_le hd hdle
    rw [hFg, hGg] at hGroup
    exact hGroup.trans ((hds.tsum_le_tsum hdle hda).trans_eq ((ha k).tsum_mul_right _))
  have hder (k : EnergyKey) :
      ‖iteratedDeriv 2 (f k) 0 - iteratedDeriv 2 (g k) 0‖ ≤ 2 * b k := by
    have hh := norm_iteratedDeriv_two_le_of_quadratic_bound (f k - g k) (b k)
      ((hsf k).sub (hsg k)) (Filter.Eventually.of_forall (hquad k))
    rwa [iteratedDeriv_sub (hsf k) (hsg k)] at hh
  have hb' := hb.mul_left 2
  have h := hb'.of_nonneg_of_le (fun _ => norm_nonneg _) hder
  refine ⟨h, (h.tsum_le_tsum hder hb').trans ?_⟩
  rw [hb.tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left hbb (by norm_num)).trans_eq (by ring)

end SigmaModel.CountTransferCover


