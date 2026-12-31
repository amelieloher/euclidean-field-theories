module

public import SigmaModel.Proofs.Step.WindowRetained.CumulantGather
public import SigmaModel.Proofs.Step.WindowRetained.RealFactors

/-! All retained ordinary cumulants are real and independent of the smooth and cover
families. Transfer the real estimate to any RCLike scalar field (L2008–L2024). -/

public section

namespace SigmaModel.WindowRetained

open Classical MeasureTheory Finset

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (X₀ : StepData) (D : BulkPart 𝕜 n)

local notation "X" => X₀.onPlane D
local notation "XR" => X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩

theorem factorMean_ofReal (B : Finset Lattice) (V : Config Lattice n)
    (k : TermKind) (hk : k ≠ .smooth) (o : Lattice) (P : Finset Lattice)
    (j : Fin 3) (hj : (j : ℕ) < 2) :
    factorMean X B V (.term k o P j) =
      ((factorMean XR B V (.term k o P j) : ℝ) : 𝕜) := by
  unfold factorMean
  have he (z : (X).free B ∅ × Fin n → ℝ) :
      (X).factor ((X).calmState B V z) (.term k o P j) =
        ((XR).factor ((XR).calmState B V z) (.term k o P j) : 𝕜) :=
    factor_ofReal X₀ D _ k hk o P j hj
  simp_rw [he, integral_ofReal]
  rfl

theorem factorJoint_ofReal (B : Finset Lattice) (V : Config Lattice n)
    (k l : TermKind) (hk : k ≠ .smooth) (hl : l ≠ .smooth)
    (o p : Lattice) (R S : Finset Lattice) :
    factorJoint X B V (.term k o R 0) (.term l p S 0) =
      ((factorJoint XR B V (.term k o R 0) (.term l p S 0) : ℝ) : 𝕜) := by
  unfold factorJoint
  have hs (z : (X).free B ∅ × Fin n → ℝ) :
      (X).calmState B V z = (XR).calmState B V z := rfl
  have he (z : (X).free B ∅ × Fin n → ℝ) :
      (X).factor ((X).calmState B V z) (.term k o R 0) *
        (X).factor ((X).calmState B V z) (.term l p S 0) =
      (↑((XR).factor ((XR).calmState B V z) (.term k o R 0) *
        (XR).factor ((XR).calmState B V z) (.term l p S 0)) : 𝕜) := by
    rw [factor_ofReal X₀ D _ k hk o R 0 (by decide),
      factor_ofReal X₀ D _ l hl p S 0 (by decide), RCLike.ofReal_mul, hs]
  simp_rw [he, integral_ofReal]
  rfl

theorem connectedJoint_ofReal (B : Finset Lattice) (V : Config Lattice n)
    (a b : StepLabel Lattice Lattice) (ha : a.order = 2) (hb : b.order = 2) :
    connectedJoint X B V a b = ((connectedJoint XR B V a b : ℝ) : 𝕜) := by
  obtain ⟨k,o,R,rfl,hk⟩ := order_two_label a ha
  obtain ⟨l,p,S,rfl,hl⟩ := order_two_label b hb
  have hks : k ≠ .smooth := fun he => by subst k; simp [TermKind.order] at hk
  have hls : l ≠ .smooth := fun he => by subst l; simp [TermKind.order] at hl
  unfold connectedJoint
  by_cases hd : Disjoint ((X).supp (.term k o R 0)) ((X).supp (.term l p S 0))
  · have hd' : Disjoint ((XR).supp (.term k o R 0)) ((XR).supp (.term l p S 0)) := hd
    rw [ite_eq_left hd,ite_eq_left hd',RCLike.ofReal_mul,
      factorMean_ofReal X₀ D B V k hks o R 0 (by decide),
      factorMean_ofReal X₀ D B V l hls p S 0 (by decide)]
  · have hd' : ¬ Disjoint ((XR).supp (.term k o R 0)) ((XR).supp (.term l p S 0)) := hd
    rw [ite_eq_right hd,ite_eq_right hd']
    exact factorJoint_ofReal X₀ D B V k l hks hls o p R S

/-- Exact transfer of the ordinary gathered logarithm using the same common region
for both scalar fields. -/
theorem gathered_ordinary_ofReal (Y : Lattice) (B : Finset Lattice) (V : Config Lattice n)
    (h : CommonRegion X ((X).T'.ball (X).M' Y) B V)
    (hR : CommonRegion XR ((XR).T'.ball (XR).M' Y) B V)
    (L : Finset (StepLabel Lattice Lattice))
    (hL : ∀ a, a ∈ L ↔ a.order < 6 ∧ (X).supp a ⊆ (X).T'.ball (X).M' Y) :
    let P := (X).T'.ball (X).M' Y;
    let E := (X).T'.bondsIn P;
    ((X).lowOut - (X).smoothSingles).gather (X).T' (X).M' Y P E V =
      ((((XR).lowOut - (XR).smoothSingles).gather (XR).T' (XR).M' Y P E V : ℝ) : 𝕜) := by
  classical
  dsimp only
  let F := L.filter IsOrdinaryFirst
  let A := L.filter (fun a => a.order = 2)
  have hmF (a : StepLabel Lattice Lattice) (ha : a ∈ F) :
      factorMean X B V a = ((factorMean XR B V a : ℝ) : 𝕜) := by
    obtain ⟨k,o,R,rfl,hk⟩ := (mem_filter.mp ha).2
    exact factorMean_ofReal X₀ D B V k hk o R 0 (by decide)
  have hmA (a : StepLabel Lattice Lattice) (ha : a ∈ A) :
      factorMean X B V a = ((factorMean XR B V a : ℝ) : 𝕜) := by
    obtain ⟨k,o,R,rfl,hk⟩ := order_two_label a (mem_filter.mp ha).2
    exact factorMean_ofReal X₀ D B V k (fun he => by subst k; simp [TermKind.order] at hk) o R 0
        (by decide)
  have hmD (a : StepLabel Lattice Lattice) (ha : a ∈ A) :
      factorMean X B V (repeatedLabel a) = ((factorMean XR B V (repeatedLabel a) : ℝ) : 𝕜) := by
    obtain ⟨k,o,R,rfl,hk⟩ := order_two_label a (mem_filter.mp ha).2
    exact factorMean_ofReal X₀ D B V k (fun he => by subst k; simp [TermKind.order] at hk) o R 1
        (by decide)
  have hcast : ∀ a Y, (X).anchor a Y = (XR).anchor a Y := fun _ _ => rfl
  apply neg_injective
  rw [← RCLike.ofReal_neg, gather_cumulants X Y B V h L hL]
  change _ = ((-((XR).lowOut - (XR).smoothSingles).gather (XR).T' (XR).M' Y
    ((XR).T'.ball (XR).M' Y) ((XR).T'.bondsIn ((XR).T'.ball (XR).M' Y)) V : ℝ) : 𝕜)
  rw [gather_cumulants XR Y B V hR L hL]
  simp only [RCLike.ofReal_add,RCLike.ofReal_inv,RCLike.ofReal_ofNat,RCLike.ofReal_mul]
  rw [RCLike.ofReal_sum, RCLike.ofReal_sum, RCLike.ofReal_sum]
  congr 1
  · congr 1
    · apply sum_congr rfl
      intro a ha
      rw [hmF a ha,hcast,RCLike.ofReal_mul]
      simp [RCLike.ofReal_real_eq_id]
    · congr 1
      apply sum_congr rfl
      intro p hp
      obtain ⟨ha,hb⟩ := mem_product.mp hp
      rw [connectedJoint_ofReal X₀ D B V p.1 p.2 (mem_filter.mp ha).2 (mem_filter.mp hb).2,
        hmA p.1 ha, hmA p.2 hb, hcast]
      simp [RCLike.ofReal_mul,RCLike.ofReal_sub]
  · congr 1
    apply sum_congr rfl
    intro a ha
    rw [connectedJoint_ofReal X₀ D B V a a (mem_filter.mp ha).2 (mem_filter.mp ha).2,
      hmD a ha,hcast]
    simp only [RCLike.ofReal_mul,RCLike.ofReal_sub,RCLike.ofReal_real_eq_id,id_eq,
      RCLike.ofReal_ofNat]

end SigmaModel.WindowRetained
