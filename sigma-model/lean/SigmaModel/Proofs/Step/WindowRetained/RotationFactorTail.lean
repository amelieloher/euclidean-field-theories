module

public import SigmaModel.Proofs.Step.WindowRetained.FactorTail
public import SigmaModel.Proofs.Step.WindowRetained.TermScaleMono
public import SigmaModel.Proofs.Step.WindowRetained.OutputRead
public import SigmaModel.Proofs.Step.WindowRetained.PathToSmooth
public import SigmaModel.Proofs.Tools.SpinJet.Relative

/-! Transfer the polynomial ordinary factor bounds to the fixed output read set
and tested spin jets, LowWindowRetainedBound, L2028–L2034. -/

public section

namespace SigmaModel.WindowRetained

open Classical LiftFlatScore Finset

/-- Arbitrary finite rotation directions at a finite set of sites have a
common ordinary jet bound. -/
theorem finite_extended_spin_jets {n m : ℕ} (S P : Finset Lattice)
    (Y : Lattice) (V : Config Lattice n) (A : Fin m → Lattice → Skew n)
    (T₀ : ℝ) (hT₀ : 0 ≤ T₀) :
    ∃ T ≥ T₀, ∀ y ∈ S, LiftFlatScore.JetAt 8
      (fun t => (constantExtension P Y (rotateSpins A t V) y : Amb n)) 0 T := by
  let W := fun t : Fin m → ℝ => constantExtension P Y (rotateSpins A t V)
  let b := fun y k => ‖iteratedFDeriv ℝ k (fun t => (W t y : Amb n)) 0‖
  let T := T₀ + ∑ y ∈ S, ∑ k ∈ range 9, b y k
  have hsum : 0 ≤ ∑ y ∈ S, ∑ k ∈ range 9, b y k :=
    sum_nonneg fun y _ => sum_nonneg fun k _ => norm_nonneg _
  refine ⟨T,by dsimp [T]; linarith,fun y hy => ⟨?_,?_⟩⟩
  · by_cases h : y ∈ P
    · simp only [constantExtension,ite_eq_left h]
      exact (Tools.rotation_spin_smooth A V y).contDiffAt
    · simp only [constantExtension,ite_eq_right h]
      exact (Tools.rotation_spin_smooth A V Y).contDiffAt
  · intro k hk
    change b y k ≤ T
    calc
      _ ≤ ∑ j ∈ range 9, b y j := single_le_sum (fun i _ => norm_nonneg _)
        (mem_range.mpr (by omega))
      _ ≤ ∑ y ∈ S, ∑ i ∈ range 9, b y i :=
        single_le_sum (f := fun z => ∑ i ∈ range 9, b z i)
          (fun z _ => sum_nonneg fun _ _ => norm_nonneg _) hy
      _ ≤ T := by dsimp [T]; linarith

/-- A polynomial-sized regional scale on tested directions controls every
retained masked factor and its repeated label. -/
theorem factor_smooth_tail (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (X : StepOn ℝ n Lattice Lattice) (B P : Finset Lattice) (Y : Lattice)
      (Z : X.free B ∅ × Fin n → ℝ) (T t : ℝ)
      (k : TermKind) (o : Lattice) (R : Finset Lattice)
      (r : ℕ) (δ κ : ℝ),
      RetainedReadGeometry X r δ κ → PhysicalTermScale X B T → CutoffPathScale X T t →
      C ≤ T → ‖Z‖ ≤ T → X.supp (.term k o R 0) ⊆ B →
      (k.order = 2 ∨ (k.order = 4 ∧ k ≠ .smooth)) →
      (∀ V : Config Lattice n, (∀ e ∈ Periods.plane.bondsIn P,
        ‖Periods.plane.diff V e‖ < 4*X.u') →
        ∀ m ≤ 8, ∀ A : Fin m → Lattice → Skew n,
        (∀ j x v, ‖Matrix.toEuclideanLin (A j x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
          X.u' * (1+(Periods.plane.graphDist x Y:ℝ))^8 * ‖v‖) →
        ∀ y ∈ B, LiftFlatScore.JetAt 8
          (fun z => (constantExtension P Y (rotateSpins A z V) y : Amb n)) 0 T) →
      Periods.plane.SmoothLe 8 X.u' Y (Periods.plane.bondsIn P)
        (fun V => X.factor (X.calmState B (constantExtension P Y V) Z) (.term k o R 0))
        (9*T^280000*termCharge X k o R) ∧
      Periods.plane.SmoothLe 8 X.u' Y (Periods.plane.bondsIn P)
        (fun V => X.factor (X.calmState B (constantExtension P Y V) Z) (.term k o R 1))
        (9*T^280000*termCharge X k o R^2) := by
  obtain ⟨C,hC,h⟩ := ordinary_factor_tail n
  refine ⟨C,hC,?_⟩
  intro X B P Y Z T t k o R r δ κ hg hs hcut hCT hZ hS hk hpath
  let f (j : Fin 3) (V : Config Lattice n) :=
    X.factor (X.calmState B (constantExtension P Y V) Z) (.term k o R j)
  have hT₀ : 0 ≤ T := by linarith [hs.large]
  have hsm (V : Config Lattice n) (_hV : ∀ e ∈ Periods.plane.bondsIn P,
      ‖Periods.plane.diff V e‖ < 4*X.u') (m : ℕ) (A : Fin m → Lattice → Skew n) :
      ContDiffAt ℝ 8 (fun z => f 0 (rotateSpins A z V)) 0 ∧
      ContDiffAt ℝ 8 (fun z => f 1 (rotateSpins A z V)) 0 := by
    obtain ⟨T',hTT',hspin⟩ := finite_extended_spin_jets B P Y V A T hT₀
    have H := h X B (fun z => constantExtension P Y (rotateSpins A z V)) 0 Z T' t k o R
      r δ κ hg (hs.mono hTT') (hcut.mono hTT') (hCT.trans hTT') (hZ.trans hTT') hspin hS hk
    exact ⟨H.1.smooth,H.2.smooth⟩
  have hjet (V : Config Lattice n) (hV : ∀ e ∈ Periods.plane.bondsIn P,
      ‖Periods.plane.diff V e‖ < 4*X.u') (m : ℕ) (hm : m ≤ 8)
      (A : Fin m → Lattice → Skew n)
      (hA : ∀ j x v, ‖Matrix.toEuclideanLin (A j x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
        X.u'*(1+(Periods.plane.graphDist x Y:ℝ))^8*‖v‖) :=
    h X B (fun z => constantExtension P Y (rotateSpins A z V)) 0 Z T t k o R
      r δ κ hg hs hcut hCT hZ (hpath V hV m hm A hA) hS hk
  constructor
  · have H := smoothLe_of_path_jets (f 0) (T^280000*termCharge X k o R)
      (fun V hV m A => (hsm V hV m A).1) (fun V hV m hm A hA => (hjet V hV m hm A hA).1)
    convert H using 1
    ring
  · have H := smoothLe_of_path_jets (f 1) (T^280000*termCharge X k o R^2)
      (fun V hV m A => (hsm V hV m A).2) (fun V hV m hm A hA => (hjet V hV m hm A hA).2)
    convert H using 1
    ring

end SigmaModel.WindowRetained
