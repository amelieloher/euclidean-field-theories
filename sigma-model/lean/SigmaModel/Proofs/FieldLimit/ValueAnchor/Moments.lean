module

public import SigmaModel.Proofs.FieldLimit.ValueAnchor.Finish
public import SigmaModel.Proofs.FieldLimit.ValueAnchor.Chord
public import SigmaModel.Proofs.FieldLimit.ValueAnchor.Defect
public import SigmaModel.Proofs.FieldLimit.ValueAnchor.Placement
public import SigmaModel.Proofs.FieldLimit.ValueAnchor.Scales

/-! Transfer the local estimates of L7954 and obtain the three value bounds, L7955–L7958. -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.FieldValueAnchor

/-- Budgets for the direction, axis and ancestor moments on the comparison period. -/
structure LocalMoments {n L k d t : ℕ} [NeZero L] [NeZero t]
    (β c p : ℝ) (ρ : ℝ → ℝ) (S B b : ℕ → ℝ) (g : ℕ → StepGrid)
    (Cd Cs Cg : ℝ) : Prop where
  dir : ∀ a : Site (towerSide L t (k+d) 0) (towerSide L t (k+d) 0),
    eLpNorm (fun q => mobDirection (L := L) ρ c S k (ambient (mobCellSpins a q)) -
      meanDir q (square a (L^k))) (ENNReal.ofReal (8*p))
      (torusLaw β (towerSide L t (k+d) 0) (towerSide L t (k+d) 0) n) ≤
      ENNReal.ofReal (Cd / (S k)^2)
  axis : let X := rectChain (towerSide L t (k+d)) (towerSide L t (k+d))
    let μ := X.locHistoryLaw (n := n) g b β (k+d)
    ∀ z, SpinLpLe μ (Real.toNNReal (8*p)) (fun q => meanDir (q 0)
      (square ((X.per 0).proj (fun i => (L ^ k : ℕ) * z i)) (L ^ k)) -
      (q ⟨k, by omega⟩ ((X.per k).proj z) : Amb n)) (4*Cs/Real.sqrt (S k))
  cost : let X := rectChain (towerSide L t (k+d)) (towerSide L t (k+d))
    let μ := X.locHistoryLaw (n := n) g b β (k+d)
    ∀ x : X.Grp k, eLpNorm (fun q : X.LocHistory (k+d) n =>
      (q ⟨k, by omega⟩ x : Amb n) - q (Fin.last (k+d)) (X.liftAncestor g k d x))
      (ENNReal.ofReal (8*p)) μ ≤ ENNReal.ofReal (Cg*Real.sqrt (d / B (k+d)))

/-- Use a single admitted dyadic comparison law and the local moments to
bound the smooth anchor and every integrable zero-mass test. -/
theorem moments_finish {n L R k d t : ℕ} [NeZero L] [NeZero R] [NeZero t]
    (hn : 3 ≤ n) (hL : 4 ≤ L) {β c p m : ℝ} (hp : 2 ≤ p) (hm : 2 ≤ m)
    {ρ : ℝ → ℝ} {S B b : ℕ → ℝ} {K : StepRules} {φ : ℝ → ℝ} {Ag : ℕ → ℝ}
    (hgrid : K.grid = fun _ => ordinaryGrid φ L)
    (hcompat : (rectChain (towerSide L t (k+d)) (towerSide L t (k+d))).IsCompatible
      K.grid (k+d))
    (hreg : ∀ i < k+d, (K.grid i).IsRegular Ag ∧ 0 < b i)
    (hb : 1 ≤ S k) (hBj : S k / 8 ≤ B (k+d))
    (hsize : 100*m^2 ≤ (L : ℝ)^d)
    (hdep : (d : ℝ) ≤ ((Real.log 100 / Real.log 2 + 2) / Real.log L +
      1 / Real.log 2) * Real.log (2*m))
    (hfit : 4*L^(k+d) ≤ R) (hfitP : L^k ≤ towerSide L t (k+d) 0)
    {Cd Cs Cg Ct : ℝ} (hCd : 0 ≤ Cd) (hCs : 0 ≤ Cs) (hCg : 0 ≤ Cg) (hCt : 0 ≤ Ct)
    (hs : Continuous (mobDirection (n := n) (L := L) ρ c S k))
    (hunit : ∀ q : Config (MobOffset (L^k)) n, ‖mobDirection (L := L) ρ c S k (ambient q)‖ ≤ 1)
    (hlocal : LocalMoments (n := n) (L := L) (k := k) (d := d) (t := t)
      β c p ρ S B b K.grid Cd Cs Cg)
    (hside : let P := towerSide L t (k+d) 0
      ∀ (a : Site 0 0) (s : ℕ), 4*s ≤ R →
      ∀ (F : Config (square a s) n → ℝ) (q : ℝ), Measurable F → 1 ≤ q →
      eLpNorm (massRead (t := R) (w := R) Subtype.val F) (ENNReal.ofReal q)
        (torusLaw β R R n) ≤ ENNReal.ofReal Ct *
      eLpNorm (massRead (t := P) (w := P) Subtype.val F) (ENNReal.ofReal (4*q))
        (torusLaw β P P n))
    {ζ h : E2 → ℝ} (hζ : IsFieldCutoff ζ) (hh : IsAnchorWeight h) :
    let Klog := (Real.log 100 / Real.log 2 + 2) / Real.log L + 1 / Real.log 2
    let F₁ := Ct * (2 * ((Cd+4*Cs) / Real.sqrt (Real.log 2) + Cg * Real.sqrt (8*Klog)))
    let C := max 1 (max F₁ (2*Ct*Cd / Real.log 2 + F₁^2))
    let e := fieldMeanAnchor (t := R) (w := R) (n := n) (L := L) ρ c S k m ζ h
    let ν := torusLaw β R R n
    (∀ q, ‖e q‖ ≤ 1) ∧
    eLpNorm (fun q => 1 - ‖e q‖^2) (ENNReal.ofReal p) ν ≤
      ENNReal.ofReal (C*Real.log (2*m)/S k) ∧
    ∀ f : E2 → ℝ, Integrable f → (∫ x, f x) = 0 →
      eLpNorm (fieldSmooth (L := L) ρ c S k m ζ h f) (ENNReal.ofReal p) ν ≤
        ENNReal.ofReal (C*Real.sqrt (Real.log (2*m))) * eLpNorm f 1 volume := by
  let P := towerSide L t (k+d) 0
  let pp := Real.toNNReal (8*p)
  let pn := Real.toNNReal p
  have hpp : 1 ≤ pp := by exact_mod_cast (show 1 ≤ (pp : ℝ) by
    simp [pp, Real.coe_toNNReal _ (by linarith : 0 ≤ 8*p)]; linarith)
  have hpn : 1 ≤ pn := by exact_mod_cast (show 1 ≤ (pn : ℝ) by
    simp [pn, Real.coe_toNNReal _ (by linarith : 0 ≤ p)]; linarith)
  have hppcast : (pp : ℝ≥0∞) = ENNReal.ofReal (8*p) := rfl
  have hpncast : (pn : ℝ≥0∞) = ENNReal.ofReal p := rfl
  have h2pn : ((2*pn : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (2*p) := by
    rw [ENNReal.coe_mul, hpncast, ENNReal.coe_ofNat, ENNReal.ofReal_mul (by norm_num)]
    simp
  have hpk : L^k ≤ L^(k+d) := Nat.pow_le_pow_right (by omega) (Nat.le_add_right ..)
  obtain ⟨o, ho⟩ := centered_cells (L := L) (k := k) hm hsize
  have ho0 := ho 0 (by
    rw [show Bg.latticeRadius 0 = 0 by
      unfold Bg.latticeRadius
      simp only [Pi.zero_apply, Int.cast_zero]
      rw [show WithLp.toLp 2 (fun _ : Fin 2 => (0 : ℝ)) = 0 by rfl, norm_zero]]
    positivity)
  let A' := Ct * (2*(Cd/(S k)^2))
  let D' := Ct * (2*(Cd/(S k)^2 + 4*Cs/Real.sqrt (S k) +
    Cg*Real.sqrt (d / B (k+d))))
  have hdef (z : Lattice) : SpinLpLe (torusLaw β R R n) pn
      (fun q => 1 - ‖fieldDirection (L := L) ρ c S k z q‖^2) A' := by
    refine ⟨?_, ?_⟩
    · exact (continuous_const.sub
        ((direction_continuous (R := R) hs z).norm.pow 2)).stronglyMeasurable
    · rw [hpncast]
      exact transfer_defect hn hfitP hCt hs hunit
        (fun a F hF => hside a (L^k) (by omega) F p hF (by linarith))
        (fun a => by
          let : IsProbabilityMeasure (torusLaw β P P n) :=
            isProbabilityMeasure_torusLaw (by omega) β P P
          exact (eLpNorm_le_eLpNorm_of_exponent_le
            (ENNReal.ofReal_le_ofReal (by linarith : 4*p ≤ 8*p))).trans (hlocal.dir a))
        (fieldCorner R R (L^k) z)
  have hchord (z : Lattice) (hz : Bg.latticeRadius z ≤ 4*m^2) :
      SpinLpLe (torusLaw β R R n) (2*pn)
        (fieldDirection (L := L) ρ c S k z - fieldDirection (L := L) ρ c S k 0) D' := by
    refine ⟨((direction_continuous hs z).sub (direction_continuous hs 0)).stronglyMeasurable, ?_⟩
    rw [h2pn]
    have hc := dyadic_pair hpp hn (by positivity : 0 ≤ Cd/(S k)^2)
      (by positivity : 0 ≤ 4*Cs/Real.sqrt (S k))
      (by positivity : 0 ≤ Cg*Real.sqrt (d/B (k+d))) hs
      (by omega : 0 < L) hgrid hcompat hreg
      (fun z => by rw [hppcast]; exact hlocal.dir (fieldCorner P P (L^k) z))
      hlocal.axis (by simpa only [hppcast] using hlocal.cost)
      (o+z) (o+0) (ho z hz).1 ho0.1
    rw [hppcast] at hc
    have ht := transfer_chord hs hCt 0 (L^(k+d)) (o+z) (o+0) (ho z hz).2 ho0.2
      (fun F hF => hside 0 (L^(k+d)) hfit F (2*p) hF (by linarith))
      (by simpa only [show 4*(2*p)=8*p by ring] using hc)
    rw [chord_translate hn hs _ z 0 o] at ht
    exact ht
  obtain ⟨hE, hdef', hzero⟩ := averaging hn hm ρ hζ hh hpn
    (by dsimp [A']; positivity) (by dsimp [D']; positivity)
    (fun z q => hunit (mobCellSpins (fieldCorner R R (L^k) z) q))
    (fun z => (direction_continuous hs z).stronglyMeasurable) hdef hchord
  have hbudget := budgets hm hb hBj (by positivity : (0:ℝ) ≤ d) hdep
    hCt hCd hCs hCg (by
      have : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
      positivity)
  rw [hpncast] at hdef' hzero
  dsimp only
  refine ⟨hE, hdef'.trans (ENNReal.ofReal_le_ofReal (hbudget.1.trans ?_)), ?_⟩
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right 1 _))
      (Real.log_nonneg (by linarith))) (by linarith)
  · intro f hf hf0
    refine (hzero f hf hf0).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (hbudget.2.trans ?_)) _)
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right 1 _))
      (Real.sqrt_nonneg _)

end SigmaModel.FieldValueAnchor
