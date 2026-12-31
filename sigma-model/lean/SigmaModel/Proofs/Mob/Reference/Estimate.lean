module

public import SigmaModel.Proofs.Mob.Reference.Counting
public import SigmaModel.Proofs.Mob.Reference.Scales
public import SigmaModel.Proofs.Mob.Reference.Telescope

/-! e.mob.ref (L5178–L5182): weighted defects on the terminal square. -/

public section

namespace SigmaModel.MobReferenceProof

open MeasureTheory SpinMeanProof SpinPredictionBounds CostAngleChord
open scoped ENNReal NNReal

noncomputable section

variable {n k r L : ℕ} {g : ℕ → StepGrid} {b B : ℕ → ℝ} {X : TorusChain}
    {β : ℝ} {D : SpinPredictionData n 1 g b 0} {p : ℝ≥0}

/-- The unprojected clause of the grouped-error estimate on this history. -/
@[expose] def GroupedReference (D : SpinPredictionData n 1 g b 0) (X : TorusChain)
    (β : ℝ) (k : ℕ) (p : ℝ≥0) (M Cg : ℝ) : Prop :=
  ∀ m < k, ∀ c : Lattice →₀ ℝ,
    let Γ := spinAncestorMass (X.per (0+m)) g 0 m c
    SpinLpLe (X.locHistoryLaw (n := n) g b β k) p (refDefect D X k m c)
      (Cg * (spinNoise (b (0+m)) * Real.sqrt (∑ y, Γ y^2) +
        (b (0+m))^(-M) * c.sum (fun _ v => |v|)))

theorem reference_weight_bound {C : ℕ → Lattice → Lattice → ℝ} {A : ℝ} {d : ℕ}
    (hn : 3 ≤ n) (hL : 2 ≤ L) (hr : r ≤ k) (s : MeanScales n L r b B)
    (hβ : B 0 = β) (hA : 0 ≤ A) (hlarge : 2*A ≤ B r)
    (ht : SpinPredictionTests C B k A d D) {m : ℕ} (hm : m ≤ r) (x : Lattice) :
    |D.amplitude m x / mobAmplitude n β (B r)| ≤ 3*(B m / B r)^spinNu n 1 := by
  have hB : 0 < B r := by linarith [s.terminal]
  have hpos i (hi : i ≤ r) := hB.trans_le (s.B_large hn hL hi)
  have hlarge' := hlarge.trans (s.B_large hn hL hm)
  have hZ : 0 < spinAmplitude n 1 (B 0) (B r) :=
    Real.rpow_pos_of_pos (div_pos hB (hpos 0 (Nat.zero_le _))) _
  have htest := (ht m (by omega) x).2.2.2.2.2.1
  simp only [Nat.zero_add] at htest
  have hzero : |spinAmplitude n 1 (B 0) (B r) /
      spinAmplitude n 1 (B 0) (B r)-1| ≤ A/B r := by
    rw [div_self hZ.ne', sub_self, abs_zero]
    positivity
  obtain ⟨ha, _, hratio⟩ := amplitude_ratio_bound (hpos 0 (Nat.zero_le _))
    (hpos m hm) hB hA hlarge' hlarge htest hzero
  rw [mobAmplitude, ← hβ, abs_of_pos (div_pos ha hZ)]
  exact hratio

theorem defect_moment {φ : ℝ → ℝ} {C : ℕ → Lattice → Lattice → ℝ} {A M Cg : ℝ}
    {d : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L) (hr : r ≤ k)
    (hg : g = fun _ => ordinaryGrid φ L) (hX : X.IsCompatible g k)
    (s : MeanScales n L r b B) (hβ : B 0 = β)
    (hA : 0 ≤ A) (hlarge : 2*A ≤ B r) (hCg : 0 ≤ Cg)
    (ht : SpinPredictionTests C B k A d D) (hgroup : GroupedReference D X β k p M Cg)
    (Y : Lattice) {m : ℕ} (hm : m < r) :
    let S := spinDescendants (L^k) Y none
    let c := averageCoefficients S (fun x => D.amplitude m x / mobAmplitude n β (B r))
    let R := (B m / B r)^spinNu n 1
    SpinLpLe (X.locHistoryLaw (n := n) g b β k) p (refDefect D X k m c)
      (Cg*(6*(Real.sqrt (B r))⁻¹*(R*((L : ℝ)^m/(L : ℝ)^k)) +
        3*(R*(b m)^(-M)))) := by
  intro S c R
  have hLo : 0 < L := by omega
  have hB : 0 < B r := by linarith [s.terminal]
  have hR : 0 ≤ R := Real.rpow_nonneg
    (div_nonneg (hB.le.trans (s.B_large hn hL hm.le)) hB.le) _
  have hmass := square_mass hLo (by rwa [hg] at hX) (k := 0) (h := k)
    (hm.le.trans hr) (by omega : 0+k ≤ k)
    Y (fun x => D.amplitude m x / mobAmplitude n β (B r)) (3*R) (by positivity)
    (fun x _ => reference_weight_bound hn hL hr s hβ hA hlarge ht hm.le x)
  let Γ := spinAncestorMass (X.per (0+m)) g 0 m c
  have hmass' : c.sum (fun _ v => |v|) ≤ 3*R ∧
      Real.sqrt (∑ y, Γ y^2) ≤ 3*R*((L : ℝ)^m/(L : ℝ)^k) := by
    simpa only [Γ, hg, c, S] using hmass
  have hnoise := noise_reference hn hL s hm.le
  have hbase : spinNoise (b m)*Real.sqrt (∑ y, Γ y^2) ≤
      6*(Real.sqrt (B r))⁻¹*(R*((L : ℝ)^m/(L : ℝ)^k)) := by
    have hh := mul_le_mul hnoise hmass'.2 (Real.sqrt_nonneg _) (by positivity)
    convert hh using 1
    ring
  have herr : (b m)^(-M)*c.sum (fun _ v => |v|) ≤ 3*(R*(b m)^(-M)) := by
    have hh := mul_le_mul_of_nonneg_left hmass'.1
      (Real.rpow_nonneg (s.b_pos hm.le).le (-M))
    convert hh using 1
    ring
  apply (hgroup m (hm.trans_le hr) c).mono
  simp only [Nat.zero_add] at *
  exact mul_le_mul_of_nonneg_left (add_le_add hbase herr) hCg

/-- The bound after summing over all relative levels below r. -/
theorem reference_estimate {φ : ℝ → ℝ} {C : ℕ → Lattice → Lattice → ℝ}
    {A M M' Cg G T : ℝ} {d : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L) (hr : r ≤ k)
    (hg : g = fun _ => ordinaryGrid φ L) (hX : X.IsCompatible g k)
    (s : MeanScales n L r b B) (hβ : B 0 = β) (hp : 1 ≤ p)
    (hA : 0 ≤ A) (hlarge : 2*A ≤ B r) (hCg : 0 ≤ Cg)
    (hG : 0 ≤ G) (hT : 0 ≤ T) (hM : M + 3 ≤ M')
    (ht : SpinPredictionTests C B k A d D) (hgroup : GroupedReference D X β k p M' Cg)
    (hgeo : (∑ m ∈ Finset.range r, (B m / B r)^spinNu n 1 *
        ((L : ℝ)^m/(L : ℝ)^k)) ≤ G/(L : ℝ)^(k-r))
    (htail : (∑ m ∈ Finset.range r, (B m / B r)^spinNu n 1 * (b m)^(-M')) ≤
      T*(B r)^(1-M')) (Y : Lattice) :
    let μ := X.locHistoryLaw (n := n) g b β k
    let U := fun q : X.LocHistory k n =>
      spinMeanVector 0 (L^k) (mobAmplitude n β (B r)) X Y none (q ⟨0, by omega⟩)
    let V := fun q : X.LocHistory k n =>
      (mobAmplitude n β (B r))⁻¹ • spinCellMean (L^k) Y none (fun x =>
        D.amplitude r x • (WithLp.toLp 2 fun i : Fin n =>
          D.eval (X.per r) r x (q ⟨r, Nat.lt_succ_of_le hr⟩) (fun _ => i)))
    SpinLpLe μ p (U-V)
      (Cg*(6*G+3*T)*((Real.sqrt (B r))⁻¹/(L : ℝ)^(k-r)+(B r)^(-M))) := by
  intro μ U V
  let S := spinDescendants (L^k) Y none
  let c := fun m => averageCoefficients S (fun x => D.amplitude m x / mobAmplitude n β (B r))
  let F := fun m => refDefect D X k m (c m)
  let geo := fun m => (B m / B r)^spinNu n 1 * ((L : ℝ)^m/(L : ℝ)^k)
  let tail := fun m => (B m / B r)^spinNu n 1 * (b m)^(-M')
  let a := (Real.sqrt (B r))⁻¹
  have hB : 0 < B r := by linarith [s.terminal]
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hrpos m (hm : m < r) : 0 ≤ (B m / B r)^spinNu n 1 :=
    Real.rpow_nonneg (div_nonneg (hB.le.trans (s.B_large hn hL hm.le)) hB.le) _
  have hsum := SpinLpLe.sum hp (Finset.range r) F
    (fun m => Cg*(6*a*geo m + 3*tail m))
    (fun m hm => defect_moment hn hL hr hg hX s hβ hA hlarge hCg ht hgroup Y
      (Finset.mem_range.mp hm)) (fun m hm => by
        have hh := hrpos m (Finset.mem_range.mp hm)
        have hb := s.b_pos (Finset.mem_range.mp hm).le
        dsimp [geo, tail, a]
        positivity)
  have ht' : ∑ m ∈ Finset.range r, tail m ≤ T*(B r)^(-M) :=
    htail.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le s.terminal (by linarith)) hT)
  have hsum' : SpinLpLe μ p (∑ m ∈ Finset.range r, F m)
      (Cg*(6*G+3*T)*(a/(L : ℝ)^(k-r)+(B r)^(-M))) := by
    apply hsum.mono
    simp_rw [mul_add, ← mul_assoc]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    calc
      _ ≤ (Cg*6*a)*(G/(L : ℝ)^(k-r)) + (Cg*3)*(T*(B r)^(-M)) :=
        add_le_add (mul_le_mul_of_nonneg_left hgeo (by positivity))
          (mul_le_mul_of_nonneg_left ht' (by positivity))
      _ ≤ _ := by
        have h₁ : 0 ≤ 3*T*(a/(L : ℝ)^(k-r)) := by positivity
        have h₂ : 0 ≤ 6*G*(B r)^(-M) := by positivity
        have hh : 6*G*(a/(L : ℝ)^(k-r)) + 3*T*(B r)^(-M) ≤
            (6*G+3*T)*(a/(L : ℝ)^(k-r)+(B r)^(-M)) := by nlinarith
        convert mul_le_mul_of_nonneg_left hh hCg using 1 <;> ring
  have he : U - V = fun q => (degreeOneIso n).symm ((∑ m ∈ Finset.range r, F m) q) := by
    funext q
    have hh := reference_telescope (D := D) (show 0 < L by omega) hr ht Y q
      (Z := mobAmplitude n β (B r))
    simpa only [U, V, Pi.sub_apply, F, c, S, Finset.sum_apply,
      refTest_at hr, degree_one_readout] using hh
  rw [he]
  refine ⟨(degreeOneIso n).symm.continuous.comp_stronglyMeasurable hsum'.1, ?_⟩
  refine (eLpNorm_congr_norm_ae
    ((degreeOneIso n).symm.continuous.comp_stronglyMeasurable hsum'.1).aestronglyMeasurable
    hsum'.1.aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)).trans_le hsum'.2
  exact (degreeOneIso n).symm.norm_map _

end

end SigmaModel.MobReferenceProof
