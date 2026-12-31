module

public import SigmaModel.Statements.Mass.Plane
public import SigmaModel.Proofs.Mass.PlaneSlab.Approximation
public import SigmaModel.Proofs.Mass.PlaneSlab.CovarianceLimit

/-!
# MassPlaneSlab (L6618–L6623)

The local sector estimates extend to arbitrary supported L² tests, by
orthogonal averaging, reflection and translation, and closedness of the bound.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel
namespace MassPlaneSlab

private theorem shift_iterate {n : ℕ} (k : ℕ)
    (q : Config (Site 0 0) n) (x : Site 0 0) :
    (shiftOne^[k] q) x = q (x.1 + (k : ZMod 0), x.2) := by
  induction k generalizing q with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, shiftOne]
    congr 1
    ext
    · push_cast
      ring
    · rfl

private def shiftBack {n : ℕ} (k : ℕ) (q : Config (Site 0 0) n) :
    Config (Site 0 0) n := fun x => q (x.1 - (k : ZMod 0), x.2)

private theorem reflect_twice {n : ℕ} (q : Config (Site 0 0) n) :
    reflect (reflect q) = q := by
  funext x
  simp [reflect]

private theorem shiftBack_iterate {n : ℕ} (k : ℕ) (q : Config (Site 0 0) n) :
    shiftBack k (shiftOne^[k] q) = q := by
  funext x
  simp [shiftBack, shift_iterate]

private theorem coordInt_natCast (k : ℕ) : coordInt (k : ZMod 0) = (k : ℤ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.cast_succ, show ∀ a b : ZMod 0, coordInt (a + b) =
      coordInt a + coordInt b from fun _ _ => rfl, ih]
    push_cast
    rfl

private theorem rounded_le {t : ℝ} {x : ZMod 0} (ht : 0 ≤ t)
    (hx : t ≤ (coordInt x : ℝ)) :
    coordInt (x - (⌈t⌉₊ : ZMod 0)) ≥ 0 := by
  have hnonneg : 0 ≤ coordInt x := by exact_mod_cast ht.trans hx
  have hcast : ((coordInt x).toNat : ℤ) = coordInt x := Int.toNat_of_nonneg hnonneg
  have hcastR : ((coordInt x).toNat : ℝ) = (coordInt x : ℝ) := by exact_mod_cast hcast
  have hceil : ⌈t⌉₊ ≤ (coordInt x).toNat := Nat.ceil_le.mpr (by rwa [hcastR])
  have hceil' : (⌈t⌉₊ : ℤ) ≤ coordInt x := by
    rw [← hcast]
    exact_mod_cast hceil
  change 0 ≤ coordInt x - coordInt (⌈t⌉₊ : ZMod 0)
  rw [coordInt_natCast]
  omega

private theorem halfLocal_read {n : ℕ} {P : Config (Site 0 0) n → ℝ}
    (hP : Measurable P) (hBound : ∃ C, ∀ q, |P q| ≤ C)
    (I : Finset (Site 0 0)) (hDep : DependsOn P (I : Set _))
    (σ : Site 0 0 → Site 0 0) (hσ : ∀ x ∈ I, 0 ≤ coordInt (σ x).1) :
    IsHalfLocal (fun q => P fun x => q (σ x)) := by
  classical
  obtain ⟨C, hC⟩ := hBound
  refine ⟨hP.comp (Measurable.of_eval fun x => measurable_pi_apply (σ x)),
    ⟨C, fun q => hC _⟩, I.image σ, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact hσ x hx
  · intro q r h
    exact hDep fun x hx => h (σ x) (Finset.mem_image.mpr ⟨x, hx, rfl⟩)

private theorem variance_preserving {n : ℕ} {μ : Measure (Config (Site 0 0) n)}
    {τ : Config (Site 0 0) n → Config (Site 0 0) n}
    (hτ : MeasurePreserving τ μ μ)
    {F : Config (Site 0 0) n → ℝ} (hF : Measurable F) :
    variance (F ∘ τ) μ = variance F μ := by
  have h := variance_map (μ := μ) (X := F) hF.aemeasurable hτ.measurable.aemeasurable
  rw [hτ.map_eq] at h
  exact h.symm

end MassPlaneSlab

open MassPlaneSlab

theorem MassPlaneSlab.proof : MassPlaneSlab.Stmt := by
  intro hLocal hSpatial hSpin n hn β hβ μ hμ sector m hm hmass t ht F G
    hF hG hFI hGI hFA hGA
  let : IsProbabilityMeasure μ.1 := μ.2
  let k := ⌈t⌉₊
  have hr : MeasurePreserving (reflect (n := n)) μ.1 μ.1 := by
    change MeasurePreserving (fun q x => q (-x.1, x.2)) μ.1 μ.1
    simpa [sqMap] using
      hSpatial n (by omega) β μ hμ 0 (false, true, false)
  have hb : MeasurePreserving (shiftBack (n := n) k) μ.1 μ.1 := by
    change MeasurePreserving (fun q x => q (x.1 - (k : ZMod 0), x.2)) μ.1 μ.1
    have h := hSpatial n (by omega) β μ hμ (-(k : ZMod 0), 0) (false, false, false)
    convert h using 1
    funext q x
    congr 1
    ext <;> simp [sqMap, sub_eq_add_neg, add_comm]
  have hi := hSpin n (by omega) β μ hμ
  apply covariance_bound_of_approximation (Real.exp (-(t * m))) hF hG
  intro ε hε
  obtain ⟨P, hP, hPB, ⟨I, hIA, hID⟩, hPI, hp⟩ :=
    supported_approximation hi _ hF hFA sector hFI ε hε
  obtain ⟨Q, hQ, hQB, ⟨J, hJA, hJD⟩, hQI, hq⟩ :=
    supported_approximation hi _ hG hGA sector hGI ε hε
  obtain ⟨CP, hCP⟩ := hPB
  obtain ⟨CQ, hCQ⟩ := hQB
  refine ⟨P, Q, MemLp.of_bound hP.aestronglyMeasurable CP
    (Filter.Eventually.of_forall fun q => by simpa [Real.norm_eq_abs] using hCP q),
    MemLp.of_bound hQ.aestronglyMeasurable CQ
    (Filter.Eventually.of_forall fun q => by simpa [Real.norm_eq_abs] using hCQ q),
    hp, hq, ?_⟩
  let P₀ := P ∘ reflect
  let Q₀ := Q ∘ shiftBack k
  have hPL : IsHalfLocal P₀ :=
    halfLocal_read hP.measurable ⟨CP, hCP⟩ I hID (fun x => (-x.1, x.2))
      (fun x hx => neg_nonneg.mpr (hIA x hx))
  have hQL : IsHalfLocal Q₀ :=
    halfLocal_read hQ.measurable ⟨CQ, hCQ⟩ J hJD (fun x => (x.1 - (k : ZMod 0), x.2))
      (fun x hx => rounded_le ht (hJA x hx))
  have hInv (hs : sector = true) : IsOInvariant P₀ ∧ IsOInvariant Q₀ :=
    ⟨fun g q => hPI hs g (reflect q), fun g q => hQI hs g (shiftBack k q)⟩
  have hcov := hLocal n hn β hβ μ hμ sector m hmass k P₀ Q₀ hPL hQL hInv
  have heP : P₀ ∘ reflect = P := by
    funext q
    exact congrArg P (reflect_twice q)
  have heQ : Q₀ ∘ shiftOne^[k] = Q := by
    funext q
    exact congrArg Q (shiftBack_iterate k q)
  rw [heP, heQ, variance_preserving hr hP.measurable,
    variance_preserving hb hQ.measurable] at hcov
  refine hcov.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _))
  exact neg_le_neg (mul_le_mul_of_nonneg_right (Nat.le_ceil t) hm)

end SigmaModel
