module

public import SigmaModel.Proofs.Mob.RadialReduction.InitialReference
public import SigmaModel.Proofs.Mob.RadialReduction.ReferenceTranslateRead
public import SigmaModel.Proofs.Mob.RadialReduction.Reorder
public import SigmaModel.Proofs.Mob.RadialReduction.ReferenceScale

/-! L5173–L5192. Choose the canonical reference factor at every microscopic offset. -/

public section

namespace SigmaModel.MobRadialReduction

open scoped Matrix

theorem canonical_reference {n L j l : ℕ} [NeZero L] (hn : 3 ≤ n)
    {φ : ℝ → ℝ} {g : ℕ → StepGrid} {b B : ℕ → ℝ}
    {C : ℕ → Lattice → Lattice → ℝ} {A : ℝ} {K : ℕ}
    (hg : g = fun _ => ordinaryGrid φ L)
    (hlaw : ∀ u, (g u).IsLawful)
    (hC : ∀ u Z x y, C u (x + (g u).mat *ᵥ Z) (y + (g u).mat *ᵥ Z) = C u x y)
    (T : SpinPredictionData n 1 g b 0)
    (aux : ∀ u, SpinAuxiliary L (spinRadius 1 (b (0+u))) n)
    (hnext : ∀ u < j, SpinNextTest C T aux u)
    (hT : SpinPredictionTests C B j A K T) (hl : l ≤ j) (hA : 0 < A) :
    ∃ F : ∀ x : Lattice, LocalTest
        (spinWindow (ancestor (fun _ => ordinaryGrid φ L) 0 x l) (spinRadius 1 (b l))) n 1 1 1,
      (∀ x (q : Lattice → Amb n), (F x).test (fun v => q v.1) =
        A⁻¹ • T.test l x (fun v => q v.1)) ∧
      ∀ (x z : Lattice) (q : Config Lattice n),
        T.test l (x+((L:ℤ)^l) • z) (fun v => q v.1) =
          T.test l x (fun v => q (v.1+z)) ∧
        T.amplitude l (x+((L:ℤ)^l) • z) = T.amplitude l x := by
  classical
  have htranslate := reference_translate_read hn hg hlaw hC T aux hnext hT l hl
  choose F hF using fun x => reference_factor hA T hT hl x
  have hwindow (x : Lattice) : spinPredWindow g b 0 l x =
      spinWindow (ancestor (fun _ => ordinaryGrid φ L) 0 x l) (spinRadius 1 (b l)) := by
    unfold spinPredWindow
    rw [hg]
    simp
  choose G hG using fun x => change_local_window (hwindow x) rfl (F x)
  exact ⟨G,fun x q => (hG x q).trans (hF x q),htranslate⟩

theorem reference_weight_at_target {n j l : ℕ} {g : ℕ → StepGrid} {b B : ℕ → ℝ}
    {C : ℕ → Lattice → Lattice → ℝ} {A : ℝ} {K : ℕ} {β bstar : ℝ} (hn : 3 ≤ n)
    (T : SpinPredictionData n 1 g b 0)
    (hT : SpinPredictionTests C B j A K T) (hl : l ≤ j) (hA : 0 ≤ A)
    (hB₀ : B 0 = β) (hβ : 0 < β) (hBl : 0 < B l) (hlA : A ≤ B l)
    (hb : 0 < bstar) (hcomp : B l ≤ 2*bstar) :
    ∀ x, 0 ≤ T.amplitude l x/mobAmplitude n β bstar ∧
      T.amplitude l x/mobAmplitude n β bstar ≤ 4 := by
  intro x
  have hb₀ : 0 < B 0 := hB₀.symm ▸ hβ
  have hweight := reference_weight hA T hT hl hb₀ hBl hlA x
  rw [hB₀] at hweight
  change 0 < T.amplitude l x/mobAmplitude n β (B l) ∧
    T.amplitude l x/mobAmplitude n β (B l) ≤ 2 at hweight
  have hRatio := reference_amplitude_ratio hn hβ hb hBl hcomp
  let Z := mobAmplitude n β bstar
  let Zl := mobAmplitude n β (B l)
  have hZ : 0 < Z := Real.rpow_pos_of_pos (div_pos hb hβ) _
  have hZl : 0 < Zl := Real.rpow_pos_of_pos (div_pos hBl hβ) _
  have heq : T.amplitude l x/Z = (T.amplitude l x/Zl)*(Zl/Z) := by
    field_simp [hZ.ne',hZl.ne']
  rw [show mobAmplitude n β bstar = Z from rfl,heq]
  exact ⟨mul_nonneg hweight.1.le hRatio.1.le,
    (mul_le_mul hweight.2 hRatio.2 hRatio.1.le (by norm_num)).trans_eq (by norm_num)⟩

end SigmaModel.MobRadialReduction
