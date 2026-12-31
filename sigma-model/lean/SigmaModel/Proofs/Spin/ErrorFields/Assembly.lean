module

public import SigmaModel.Proofs.Spin.ErrorFields.WeakAssembly
public import SigmaModel.Proofs.Spin.ErrorFields.FieldLp
public import SigmaModel.Proofs.Spin.Prediction.Transfer
public import SigmaModel.Proofs.Spin.Grouped.History

/-!
# Assembly of the local error identity and estimates (L3557–L3570).
-/

public section

namespace SigmaModel.SpinErrorFieldsBounds

open MeasureTheory ProbabilityTheory SpinPredictionBounds
open scoped ENNReal NNReal RealInnerProductSpace

open Classical in
/-- Assemble the actual joint norm and conditional mean bounds into the weak identity. -/
theorem assemble_local_errors {n l k : ℕ} {g : ℕ → StepGrid} {b : ℕ → ℝ}
    (D : SpinPredictionData n l g b k) (β : ℝ) (X : TorusChain) (m : ℕ) (x : Lattice)
    (p : ℝ≥0) (hp : 1 ≤ p) (M A E C : ℝ) (hA : 0 ≤ A) (hE : 0 ≤ E) (_hC : 0 ≤ C)
    (hn : 3 ≤ n) (Ag : ℕ → ℝ)
    (hX : X.IsCompatible g (k+m+1))
    (hr : ∀ i < k+m+1, (g i).IsRegular Ag ∧ 0 < b i) :
    let i := k+m
    let T := X.per i
    let T' := X.per (i+1)
    let o := ancestor g k x m
    let O := ancestor g k x (m+1)
    let μ := X.spinJoint (n := n) g b β i
    let g₀ := spinNoise (b i)
    let S := spinPredWindow g b k m x
    let F := fun (v : X.Grp i → Amb n) => D.test m x (fun y : S => v (T.proj y.1))
    ∀ (U : Config (X.Grp i) n × Config (X.Grp (i+1)) n → SpinTensorField (X.Grp i) n l)
      (Q : Config (X.Grp (i+1)) n → Tensor n l)
      (err : (Fin l → Fin n) → Config (X.Grp i) n × Config (X.Grp (i+1)) n → ℝ),
    StronglyMeasurable U →
    (∀ V, Integrable (D.eval T m x) (X.locBelow g b β i V)) →
    (∀ j, SpinLpLe μ p (err j) (E*(b i)^(-M))) →
    (∀ V j, SpinWeakDivergence (X.locBelow g b β i V)
      (fun q y => U (q,V) y j) (fun q => D.eval T m x q j - Q V j - err j (q,V))) →
    SpinLpLe (X.locMarginal g b β (i+1)) p
      (fun V => ∫ q, D.defect X m x q V ∂X.locBelow g b β i V) (A*(b i)^(-M)) →
    (∀ y : X.Grp i, let w := spinDecay (T.dist y (T.proj o))
      (∀ q V j, (y ∉ (spinWindow o (6*spinRadius 1 (b i))).image T.proj → U (q,V) y j = 0) ∧
        ‖U (q,V) y j‖ ≤ C*g₀^2*w) ∧
      SpinLpLe μ p (fun q => spinFieldProject (U q) (harmonic l (q.2 (T'.proj O))) y)
        (C*g₀^3*w) ∧
      SpinLpLe μ p (fun q =>
        (spinSiteDeriv (fun v => inner ℝ (F v) (harmonic l (q.2 (T'.proj O)))) q.1 y).toReal)
        (C*g₀*w)) →
    SpinLocalErrors D β X m x p M (max C (Fintype.card (Fin l → Fin n)*(2*E+A))) := by
  classical
  intro i T T' o O μ g₀ S F U Q err hU hf herr hweak hmean hfield
  let ν := X.locMarginal (n := n) g b β (i+1)
  let κ := LocHistoryProof.bayesKernel (n := n) X g b β i
  let : IsProbabilityMeasure ν :=
    (LocHistoryMarginals.proof n hn g Ag b β (i+1) X hX hr).2 ⟨i+1,by omega⟩ |>.2.2.1
  let : IsMarkovKernel κ :=
    LocHistoryProof.bayes_markov X g b β BlockKernel.proof Ag (by omega) hr i (by omega)
  have hκ (V : Config (X.Grp (i+1)) n) : κ V = X.locBelow g b β i V :=
    LocHistoryProof.bayes_eq_below X g b β BlockKernel.proof Ag (by omega) hr i (by omega) V
  have hswap := joint_swap (β := β) hn hX hr
  have hbi : 0 < b i := (hr i (by omega)).2
  let R := fun V => D.factor m x • D.eval T' (m+1) x V
  have hh := tensor_error_assembly ν κ p hp (D.eval T m x) Q R (U ∘ Prod.swap)
    (fun j => err j ∘ Prod.swap) (E*(b i)^(-M)) (A*(b i)^(-M))
    (mul_nonneg hE (Real.rpow_nonneg hbi.le _))
    (mul_nonneg hA (Real.rpow_nonneg hbi.le _))
    (fun V => by rw [hκ]; exact hf V)
    (fun j => SpinGrouped.lp_comp (herr j) hswap)
    (fun V j => by rw [hκ]; exact hweak V j)
    (by simp_rw [hκ]; exact hmean)
  obtain ⟨e,he,hwe⟩ := hh
  let C' := max C (Fintype.card (Fin l → Fin n)*(2*E+A))
  let es := e ∘ Prod.swap
  have hs' : MeasurePreserving (Prod.swap : Config (X.Grp i) n × Config (X.Grp (i+1)) n → _)
      μ (ν ⊗ₘ κ) := by
    refine ⟨measurable_swap,?_⟩
    change (X.spinJoint (n := n) g b β (k+m)).map Prod.swap = _
    rw [← hswap.map_eq,Measure.map_map measurable_swap measurable_swap]
    simp
    rfl
  have he' := SpinGrouped.lp_comp he hs'
  refine ⟨U,es,hU,⟨he'.1,he'.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩,
    fun V j => ?_,fun y => ?_⟩
  · calc
      _ = (Fintype.card (Fin l → Fin n)*(2*E+A))*(b i)^(-M) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · have hh := hwe V j
    rw [hκ] at hh
    exact hh
  · obtain ⟨hpoint,hproj,hgrad⟩ := hfield y
    let w := spinDecay (T.dist y (T.proj o))
    have hw : 0 ≤ w := decay_nonneg (Tools.dist_nonneg T _ _)
    have hg₀ : 0 ≤ g₀ := by unfold g₀ spinNoise; positivity
    have hle (a : ℕ) : C*g₀^a*w ≤ C'*g₀^a*w :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (pow_nonneg hg₀ a)) hw
    exact ⟨fun q V j => ⟨(hpoint q V j).1,(hpoint q V j).2.trans (hle 2)⟩,
      ⟨hproj.1,hproj.2.trans (ENNReal.ofReal_le_ofReal (hle 3))⟩,
      ⟨hgrad.1,hgrad.2.trans (ENNReal.ofReal_le_ofReal (by simpa only [pow_one] using hle 1))⟩⟩

end SigmaModel.SpinErrorFieldsBounds

