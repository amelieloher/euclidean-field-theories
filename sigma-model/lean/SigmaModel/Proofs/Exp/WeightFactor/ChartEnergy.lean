module

public import SigmaModel.Proofs.Exp.WeightFactor.ChartPair
public import SigmaModel.Proofs.Exp.WeightFactor.EnergyPairs
import SigmaModel.Proofs.Exp.MarkedJet.CompulsoryJets

/-! # Uniform energy input jets on the common rotation chart (L7073–L7078). -/

public section

namespace SigmaModel.WeightFactor.ChartPair

open LiftFlatScore

variable {n j r : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    {X₀ : StepOn ℝ n G G'} {K w : ℝ}

local notation "P" => ChartPair X₀ j K w
local notation "tol" => (ChartPair.t : P → ℝ)
local notation "E" => (Fin j → ℝ)

private theorem kernel_const (hK : 0 ≤ K) {a b : P → ℝ}
    (h : ∀ p, |a p| ≤ K ∧ |b p| ≤ K ∧ |a p-b p| ≤ p.t) :
    UniformJets r tol (fun p (_ : E) => a p) (fun p _ => b p) := by
  refine UniformJets.const hK zero_le_one ?_ ?_ ?_
  · intro p; simpa only [Real.norm_eq_abs] using (h p).1
  · intro p; simpa only [Real.norm_eq_abs] using (h p).2.1
  · intro p; simpa only [Real.norm_eq_abs,one_mul] using (h p).2.2

private theorem common_const {a b : P → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (he : ∀ p, a p = b p) (h : ∀ p, |a p| ≤ M) :
    UniformJets r tol (fun p (_ : E) => a p) (fun p _ => b p) := by
  have hab : a = b := funext he
  subst b
  exact UniformJets.of_common hM fun p =>
    (LiftFlatScore.JetAt.const r (a p) 0).mono (by simpa only [Real.norm_eq_abs] using h p)

/-- The coarse gradient is a difference of two common uniformly bounded spin jets. -/
theorem coarse_gradient (hw : 0 ≤ w) (e : EdgeOf G') :
    UniformJets r tol (fun p z => p.X.T'.diff (p.output z) e)
      (fun p z => p.Y.T'.diff (p.output z) e) := by
  have he (p : P) : p.X.T' = p.Y.T' := by rw [p.common.same]
  simp_rw [← he]
  let M := (max 1 ((j : ℝ)*w))^r
  refine UniformJets.of_common (B := M+M) (by dsimp [M]; positivity) fun p => ?_
  exact (p.rotate_jet r hw (p.X.T'.tip e)).sub (p.rotate_jet r hw e.1)

/-- The rotating block direction differs from a fixed vector of norm at most one. -/
theorem block_direction (hw : 0 ≤ w) (choice : P → G' → Option Lattice) (y : G') :
    UniformJets r tol (fun p z => (p.output z y : Amb n)-p.X.chosen (choice p) p.q y)
      (fun p z => (p.output z y : Amb n)-p.Y.chosen (choice p) p.q y) := by
  simp_rw [← ChartPair.chosen_eq]
  let M := (max 1 ((j : ℝ)*w))^r
  refine UniformJets.of_common (B := M+1) (by dsimp [M]; positivity) fun p => ?_
  have hc := MarkedJets.chosen_norm_le p.X (p.state ∅ ∅ 0) (choice p) y
  exact (p.rotate_jet r hw y).sub ((LiftFlatScore.JetAt.const r _ 0).mono hc)

private theorem fine_gradient (e : EdgeOf G) :
    UniformJets r tol (fun p (_ : E) => p.X.T.diff p.q e)
      (fun p _ => p.Y.T.diff p.q e) := by
  have he (p : P) : p.X.T = p.Y.T := by rw [p.common.same]
  simp_rw [← he]
  refine UniformJets.of_common (B := 2) (by norm_num) fun p => ?_
  apply (LiftFlatScore.JetAt.const r _ 0).mono
  unfold Periods.diff
  exact (norm_sub_le _ _).trans (by simp; norm_num)

private theorem hmask (p : P) (e : EdgeOf G) : |p.X.T.mask p.X.S.rStar p.X.u p.q e| ≤ 1 := by
  classical
  unfold Periods.mask
  split <;> norm_num
private theorem hsur (p : P) (e : EdgeOf G) :
    |surrogate p.X.S.c₀ p.X.S.dStar p.X.u ‖p.X.T.diff p.q e‖| ≤ 2 := by
  have hnorm : ‖p.X.T.diff p.q e‖ ≤ 2 := by
    unfold Periods.diff
    exact (norm_sub_le _ _).trans (by simp; norm_num)
  unfold surrogate
  split
  · rw [abs_of_nonneg (by positivity [p.c₀Bound.1])]
    have h := mul_le_mul p.c₀Bound.2
      (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (by positivity) zero_le_one
    norm_num at h
    linarith
  · rw [abs_of_nonneg (by positivity [p.dBound.1,p.uBound.1])]
    have h := mul_le_mul p.dBound.2 p.uBound.2 p.uBound.1 zero_le_one
    exact mul_le_mul (by simpa using h) hnorm (norm_nonneg _) zero_le_one |>.trans_eq
      (one_mul 2)

/-- The energy jets on the quadratic branch are controlled by the common entries and spin jets.
The scalar surrogate and input masks are fixed physical-spin values. -/
theorem energy_inputs (B : Finset G') (choice : P → G' → Option Lattice)
    (hK : 0 ≤ K) (hw : 0 ≤ w) :
    EnergyPairInputs (r := r) (d := tol)
      (fun p => p.energy B (choice p) false) (fun p => p.energy' B (choice p) false) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact common_const hK (fun p => congrArg Real.sqrt p.common.c₀) (fun p => p.kernels.sqrt)
  · intro e f
    exact kernel_const hK (fun p => p.kernels.root e f)
  · intro e f
    exact kernel_const hK (fun p => p.kernels.root' e f)
  · intro h i
    exact kernel_const hK (fun p => p.kernels.isoM _ _)
  · intro h i
    exact kernel_const hK (fun p => p.kernels.isoN _ _)
  · intro e
    apply common_const zero_le_one (h := fun p => hmask p e)
    intro p
    change p.X.T.mask p.X.S.rStar p.X.u p.q e = p.Y.T.mask p.Y.S.rStar p.Y.u p.q e
    rw [← p.common.rStar,p.common.same]
  · intro i
    change UniformJets r tol (fun _ (_ : E) => (1:ℝ)) (fun _ _ => (1:ℝ))
    exact UniformJets.of_common zero_le_one (fun p => by
      simpa only [norm_one] using LiftFlatScore.JetAt.const r (1:ℝ) (0:E))
  · intro e
    change UniformJets r tol (fun p _ => p.X.T.diff p.q e) (fun p _ => p.Y.T.diff p.q e)
    exact fine_gradient (X₀ := X₀) (K := K) (w := w) (r := r) (e : EdgeOf G)
  · intro e
    change UniformJets r tol (fun p z => p.X.T'.diff (p.output z) e)
      (fun p z => p.Y.T'.diff (p.output z) e)
    exact coarse_gradient (X₀ := X₀) (K := K) (r := r) hw (e : EdgeOf G')
  · intro y
    change UniformJets r tol (fun p z => (p.output z y : Amb n)-p.X.chosen (choice p) p.q y)
      (fun p z => (p.output z y : Amb n)-p.Y.chosen (choice p) p.q y)
    exact block_direction hw choice (y : G')
  · intro e
    simpa only [ChartPair.energy,ChartPair.energy',regionalEnergy,clippedGradient,
      EnergyData.Long,Bool.false_eq_true,false_and,ite_false] using
      coarse_gradient (r := r) hw (e : EdgeOf G')
  · intro e
    change UniformJets r tol
      (fun p _ => surrogate p.X.S.c₀ p.X.S.dStar p.X.u ‖p.X.T.diff p.q e‖)
      (fun p _ => surrogate p.Y.S.c₀ p.Y.S.dStar p.Y.u ‖p.Y.T.diff p.q e‖)
    apply common_const (by norm_num : 0 ≤ (2:ℝ)) (h := fun p => hsur p e)
    intro p
    rw [← p.common.c₀,← p.common.dStar,p.common.same]
  · intro e
    simpa only [ChartPair.energy,ChartPair.energy',regionalEnergy,EnergyData.C,EnergyData.Long,
      Bool.false_eq_true,false_and,ite_false] using
      (UniformJets.of_common (r := r) (d := tol) (f := fun _ (_ : E) => (0:ℝ)) le_rfl
        (fun p => by simpa using LiftFlatScore.JetAt.const r (0:ℝ) (0:E)))

end SigmaModel.WeightFactor.ChartPair


