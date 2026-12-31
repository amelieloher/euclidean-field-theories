module

public import SigmaModel.Proofs.Step.LowExpansion.PolynomialGather
public import SigmaModel.Proofs.Step.LowExpansion.RetainedSplit
public import SigmaModel.Proofs.Step.LowExpansion.CutFormal
public import SigmaModel.Proofs.Step.LowExpansion.TailJets
public import SigmaModel.Proofs.Step.WindowRetained.Numerator

/-! The retained old polynomial is its finite short numerator plus a displacement tail
(L2057–L2060). -/

public section

namespace SigmaModel.LowExpansionAux

open Classical LocNear

variable {n : ℕ} {X₀ : StepData} {Y : Lattice} {B : Finset Lattice} {V : Config Lattice n}
local notation "X" => X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
local notation "I" => X₀.shortIn n
variable (Z : (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).free B ∅ × Fin n → ℝ)
  (D : SampleContext (X₀ := X₀) (B := B) (Y := Y) (V := V) Z)
local notation "st" => StepOn.calmState (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩) B V Z
local notation "R" => matrixBlocks X₀ Y

/-- The finite retained templates with length exceeding the short displacement threshold. -/
noncomputable def tailTemplates (hsym : (false,false,false) ∈ X₀.sym)
    (p : ℕ × ℕ) (x : Lattice) : Finset (Fin p.2 → Site 0 0 × Site 0 0) :=
  ((poly_retained_finite Z D p.2 x hsym).toFinset).filter
    fun r => ¬ polyLength r ≤ X₀.M/1000

/-- The retained template family depends only on the geometric window. -/
theorem tailTemplates_independent {W : Config Lattice n}
    (D' : SampleContext (X₀ := X₀) (B := B) (Y := Y) (V := W) Z)
    (hs : (false,false,false) ∈ X₀.sym) :
    tailTemplates Z D hs = tailTemplates Z D' hs := by
  funext p o
  apply Finset.ext
  intro r
  simp only [tailTemplates,Finset.mem_filter,Set.Finite.mem_toFinset]

theorem tailTemplates_length (hsym : (false,false,false) ∈ X₀.sym)
    (p : ℕ × ℕ) (x : Lattice) (r : Fin p.2 → Site 0 0 × Site 0 0)
    (hr : r ∈ tailTemplates Z D hsym p x) : X₀.M/1000 ≤ polyLength r :=
  le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hr).2)

/-- Strength scaling after removal of the two inverse noise powers. -/
theorem old_scale_eq (X₀ : StepData) (hb : 0 < X₀.b) (p : ℕ × ℕ) (hp : p ∈ polyOrders) :
    X₀.eps^2 * X₀.b^((p.2:ℤ)-p.1) = X₀.eps^(2+2*p.1-2*p.2) := by
  have he := WindowRetained.eps_sq_mul_strength X₀ hb
  have he' : X₀.eps^2 = X₀.b⁻¹ := by
    rw [← one_div]
    exact (eq_div_iff hb.ne').mpr he
  simp only [polyOrders,Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num; exact he
  · norm_num
  · norm_num; exact he
  · norm_num
  · norm_num [zpow_neg]
    rw [← he']
    ring

variable (h : FormalInput.PathValues (X₀.shortIn n) (readLegs X₀ Y V (B := B) Z) X₀.eps)
  (hsym : (false,false,false) ∈ X₀.sym)
  (hu : 0 < X₀.u)
  (hshort : ∀ o ∈ matrixBlocks X₀ Y, ∀ e : EdgeOf Lattice,
    endWeight X₀.g Periods.plane Periods.plane e o ≠ 0 →
      ‖Periods.plane.diff
        ((X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).calmState B V Z).q e‖ ≤ X₀.u/2)
  (hY : wide X₀.g Periods.plane X₀.M 21 {Y} ⊆ Periods.plane.ball X₀.M' Y)
  (hM : 400 ≤ X₀.M)

local notation "J" => cutFormal (X₀.shortIn n) (X₀.M/1000)

include D hY hM in
theorem old_template_split (p : ℕ × ℕ) (x : Lattice) (hx : (I).parent x = Y)
    (hsym : (false,false,false) ∈ X₀.sym) :
    (∑' r : Fin p.2 → Site 0 0 × Site 0 0,
      if blocksOf (X).g (X).T (X).T' ((X).T.sites ((X).polyEdges r x)) ⊆ R then
        X₀.poly p.1 p.2 r * FormalInput.pathPoly I (readLegs X₀ Y V (B := B) Z) x r X₀.eps else 0) =
      (∑' r : Fin p.2 → Site 0 0 × Site 0 0,
        (J).poly p.1 p.2 r • FormalInput.pathPoly J (readLegs X₀ Y V (B := B) Z) x r X₀.eps) +
      ∑ r ∈ tailTemplates Z D hsym p x, X₀.poly p.1 p.2 r •
        FormalInput.pathPoly I (readLegs X₀ Y V (B := B) Z) x r X₀.eps := by
  have hs := retained_split
    (fun r : Fin p.2 → Site 0 0 × Site 0 0 =>
      blocksOf (X).g (X).T (X).T' ((X).T.sites ((X).polyEdges r x)) ⊆ R)
    (fun r => polyLength r ≤ X₀.M/1000)
    (fun r => X₀.poly p.1 p.2 r *
      FormalInput.pathPoly I (readLegs X₀ Y V (B := B) Z) x r X₀.eps)
    (poly_retained_finite Z D p.2 x hsym)
    (fun r hr => poly_retained_short Z D r x hx hY hM hr)
  refine hs.trans ?_
  congr 1
  apply tsum_congr
  intro r
  rw [cut_pathPoly]
  change (if polyLength r ≤ X₀.M/1000 then
    X₀.poly p.1 p.2 r * FormalInput.pathPoly I (readLegs X₀ Y V (B := B) Z) x r X₀.eps
    else 0) = cutPoly X₀.poly (X₀.M/1000) p.1 p.2 r •
      FormalInput.pathPoly I (readLegs X₀ Y V (B := B) Z) x r X₀.eps
  unfold cutPoly
  split_ifs <;> simp [smul_eq_mul]

include D h hsym hu hshort hY hM in
theorem old_numerator_gather (j : ℕ) (hb : 0 < X₀.b) :
    X₀.eps^2 * (∑ P ∈ (Periods.plane.ball X₀.M' Y).powerset.filter (fun P =>
        wide (X).g (X).T' (X).M 20 (insert Y P) ⊆ Periods.plane.ball X₀.M' Y),
      (X).polyExp st j Y P) =
    -(∑ p ∈ polyOrders.filter (·.1 = j), X₀.eps^(2+2*p.1-2*p.2) *
      ∑' x, (J).siteWeight Y x • ∑' r : Fin p.2 → Site 0 0 × Site 0 0,
        (J).poly p.1 p.2 r • FormalInput.pathPoly J (readLegs X₀ Y V (B := B) Z) x r X₀.eps) -
      oldTail I (readLegs X₀ Y V (B := B) Z) Y (polyOrders.filter (·.1 = j))
          (tailTemplates Z D hsym) X₀.eps := by
  obtain ⟨A,hA⟩ := D.gridRegular
  have h20 := (IntegralBase.wide_mono (X).g (X).T' (X).M (show (20:ℝ) ≤ 21 by norm_num)
    (Finset.Subset.refl _)).trans hY
  rw [poly_gather Z D h hsym hu hshort j h20,mul_neg,Finset.mul_sum]
  unfold oldTail
  have hneg (a b : ℝ) : -a-b = -(a+b) := by ring
  rw [hneg,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  rw [← mul_assoc,old_scale_eq X₀ hb p (Finset.mem_filter.mp hp).1,← mul_add]
  congr 1
  have hmem (x : Lattice) : x ∈ (X).sites {Y} ↔ (I).parent x = Y := by
    rw [Tools.step_mem_sites_iff X hA.lawful (FormalContraction.plane_coarse (X).g)]
    simp only [Finset.mem_singleton]
    rfl
  rw [cut_siteWeight]
  have hz (x : Lattice) (hx : x ∉ (X).sites {Y}) : (I).siteWeight Y x = 0 := by
    have hn : (I).parent x ≠ Y := fun hh => hx ((hmem x).mpr hh)
    simp [SigmaModel.FormalInput.siteWeight,hn]
  rw [tsum_eq_sum (s := (X).sites {Y}) (fun x hx => by simp [hz x hx]),
    tsum_eq_sum (s := (X).sites {Y}) (fun x hx => by simp [hz x hx]),
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  have he := (hmem x).mp hx
  rw [old_template_split Z D hY hM p x he hsym]
  simp only [SigmaModel.FormalInput.siteWeight,he,ite_true,one_smul]
  rfl

end SigmaModel.LowExpansionAux
