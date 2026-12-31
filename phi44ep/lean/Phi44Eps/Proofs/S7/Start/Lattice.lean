module

public import Phi44Eps.Proofs.S7.Start.Expansion
public import Phi44Eps.Proofs.S7.Start.Volume
import Phi44Eps.Proofs.S5.CumulantSigns.Proof
import Phi44Eps.Proofs.S5.FreeInequalities.Passage
import Phi44Eps.Proofs.S5.FreeLaws.Increase
import Phi44Eps.Proofs.S7.Flow.Signs

/-!
# The bounds on the lattice for small coupling

Paper `paper/phi44eps.tex`, lines 1951–1990. In a finite set `Λ` the law with the kernel `K` is that of `BondFlow.lean` at `t = 1`, with the bonds `K(x-y)`, `x ≠ y`, and the mass `-K(0)`. Its two-point functions, `0 ≤ t ≤ 1`, are
at most that of the free state. So the bounds of `Size.lean` and `Expansion.lean` hold in all `Λ` with the same constants, and pass to `ℤ³`.
-/

@[expose] public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.FixedLength

/-- The bonds of the kernel `K` in `Λ`. -/
noncomputable def boxBond (K : Site → ℝ) (Λ : Finset Site) (x y : Λ) : ℝ := if x = y then 0 else K (x.1 - y.1)

/-- The hypotheses on a free state on which the constants depend: the mass `-K(0)` is in `[a,A]`, the bonds are bounded by `KB` and the two-point function by `C₁` in the weighted norm. -/
structure LatticeData (a A KB C₁ : ℝ) (K : Site → ℝ) (b c g : ℝ) : Prop where
  kernel : IsInteractionKernel K
  rate : 0 ≤ c
  mass : -K 0 ∈ Set.Icc a A
  coupling : g ∈ Set.Ioc (0 : ℝ) 1
  bond_summable : Summable fun x : Site => if x = 0 then 0 else K x * Real.exp (c * siteNorm x)
  bond : ∑' x : Site, (if x = 0 then 0 else K x * Real.exp (c * siteNorm x)) ≤ KB
  pair : ∑' z, ENNReal.ofReal (twoPoint (freeState (ENNReal.ofReal g) b K 0) z * Real.exp (c * siteNorm z)) ≤ ENNReal.ofReal C₁

variable {a A KB C₁ : ℝ} {K : Site → ℝ} {b c g : ℝ}

/-- For `g < ∞` the law does not depend on the second parameter. -/
private theorem ferroLaw_param {X : Type} [Fintype X] (g b : ℝ) (J : Matrix X X ℝ) : ferroLaw (ENNReal.ofReal g) b J 0 = ferroLaw (ENNReal.ofReal g) 0 J 0 := by
  have hs : singleSpin (ENNReal.ofReal g) b = singleSpin (ENNReal.ofReal g) 0 := by simp only [singleSpin, ite_eq_right ENNReal.ofReal_ne_top]
  have h : ferroMeasure (ENNReal.ofReal g) b J 0 = ferroMeasure (ENNReal.ofReal g) 0 J 0 := by rw [ferroMeasure, ferroMeasure, hs]
  rw [ferroLaw, ferroLaw, ferroPartition, ferroPartition, h]

theorem bondLaw_box (g b : ℝ) (K : Site → ℝ) (Λ : Finset Site) :
    bondLaw g (boxBond K Λ) (-K 0) 1 = ferroLaw (ENNReal.ofReal g) b (kernelMatrix K Λ) 0 := by
  have h : bondMatrix (boxBond K Λ) (-K 0) 1 = kernelMatrix K Λ := by
    funext x y
    by_cases hxy : x = y
    · subst hxy
      simp [bondMatrix, boxBond, siteMatrix, kernelMatrix]
    · simp [bondMatrix, boxBond, siteMatrix, kernelMatrix, hxy]
  rw [bondLaw, h, ferroLaw_param g b]

theorem LatticeData.param (h : LatticeData a A KB C₁ K b c g) : IsFerroParam (ENNReal.ofReal g) b :=
  ⟨ENNReal.ofReal_pos.2 h.coupling.1, fun e => absurd e ENNReal.ofReal_ne_top⟩

theorem boxBond_nonneg (hK : IsInteractionKernel K) (Λ : Finset Site) (x y : Λ) : 0 ≤ boxBond K Λ x y := by
  unfold boxBond
  split_ifs with h
  · exact le_rfl
  · exact hK.2.1 _ (sub_ne_zero.2 fun e => h (Subtype.ext e))

theorem boxBond_symm (hK : IsInteractionKernel K) (Λ : Finset Site) (x y : Λ) : boxBond K Λ x y = boxBond K Λ y x := by
  simp only [boxBond, eq_comm (a := x) (b := y)]
  rw [← hK.1 (x.1 - y.1), neg_sub]

private theorem bond_bound (h : LatticeData a A KB C₁ K b c g) (Λ : Finset Site) : KerBound (boxDist Λ) c (boxBond K Λ) KB := by
  have key (o : Λ) : ∑ y : Λ, |boxBond K Λ y o| * Real.exp (c * boxDist Λ y o) ≤ KB := by
    have hinj : Function.Injective fun y : Λ => (y : Site) - o := fun y y' h => Subtype.ext (sub_left_injective h)
    let f (x : Site) : ℝ := if x = 0 then 0 else K x * Real.exp (c * siteNorm x)
    have hf (x : Site) : 0 ≤ f x := by
      simp only [f]
      split_ifs with hx
      · exact le_rfl
      · exact mul_nonneg (h.kernel.2.1 x hx) (Real.exp_pos _).le
    refine le_trans (le_of_eq ?_) ((h.bond_summable.sum_le_tsum (univ.map ⟨_, hinj⟩) fun x _ => hf x).trans h.bond)
    rw [sum_map]
    refine sum_congr rfl fun y _ => ?_
    rw [abs_of_nonneg (boxBond_nonneg h.kernel Λ _ _)]
    by_cases hy : y = o
    · simp [boxBond, hy, f]
    · have h1 : (y : Site) - o ≠ 0 := sub_ne_zero.2 fun e => hy (Subtype.ext e)
      simp [boxBond, hy, h1, boxDist, f]
  refine ⟨fun x => ?_, key⟩
  have h1 := key x
  simpa only [boxBond_symm h.kernel Λ _ x, (isDist_boxDist Λ).symm x] using h1

private theorem pair_mono (h : LatticeData a A KB C₁ K b c g) (Λ : Finset Site) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (x y : Λ) :
    |pairMoment (bondLaw g (boxBond K Λ) (-K 0) t) x y| ≤ |pairMoment (ferroLaw (ENNReal.ofReal g) b (kernelMatrix K Λ) 0) x y| := by
  have hg := h.coupling.1
  have h0 := boxBond_nonneg h.kernel Λ
  have hs := boxBond_symm h.kernel Λ
  rw [← bondLaw_box g b K Λ, ← cumulant_pair hg, ← cumulant_pair hg]
  refine abs_le_abs_of_nonneg (bond_nonneg hg h0 hs ht.1 _ (by simp) (by simp)) ?_
  refine (cumulantSigns Λ (ENNReal.ofReal g) (Fin 2) ![x, y] (by simp) (by simp)).2 0 0 _ _ (ferroParam_ofReal hg) (ferromagnetic_bond h0 hs ht.1)
    (ferromagnetic_bond h0 hs zero_le_one) le_rfl fun u v => ?_
  simp only [bondMatrix]
  exact add_le_add_left (mul_le_mul_of_nonneg_right ht.2 (h0 u v)) _

/-- The data of the interpolation in `Λ`. -/
theorem LatticeData.bonds (h : LatticeData a A KB C₁ K b c g) (hC₁ : 0 ≤ C₁) (Λ : Finset Site) : Bonds a A KB C₁ (boxDist Λ) c (boxBond K Λ) (-K 0) g where
  dist := isDist_boxDist Λ
  rate := h.rate
  bond_nonneg := boxBond_nonneg h.kernel Λ
  bond_symm := boxBond_symm h.kernel Λ
  bond := bond_bound h Λ
  mass := h.mass
  coupling := h.coupling
  pair t ht := by
    have h1 := kerBound_box h.param h.kernel h.pair hC₁ Λ
    exact ⟨fun x => (sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (pair_mono h Λ ht x y) (Real.exp_pos _).le).trans (h1.1 x),
      fun y => (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (pair_mono h Λ ht x y) (Real.exp_pos _).le).trans (h1.2 y)⟩

/-- **Step 2 on the lattice** (line 1955). -/
theorem exists_lattice_size (ha : 0 < a) (hKB : 0 ≤ KB) (hC₁ : 0 ≤ C₁) (n : ℕ) (hn : 1 ≤ n) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (K : Site → ℝ) (b c g : ℝ), LatticeData a A KB C₁ K b c g →
      ∑' x : PinnedFamily Site (2 * n), ENNReal.ofReal (|signedCumulant (freeState (ENNReal.ofReal g) b K 0) x.1| * Real.exp (c * familyNorm x.1)) ≤
        ENNReal.ofReal (C * g ^ (n - 1)) := by
  obtain ⟨C, hC, H⟩ := exists_size a A KB C₁ ha hKB hC₁ n hn
  refine ⟨C, hC, fun K b c g h => tsum_pinned_le_of_box (by omega) h.rate (F := fun Λ => signedCumulant (boxLaw (ENNReal.ofReal g) b K Λ 0)) (fun Λ => ?_)
    fun x => FreeInequalities.tendsto_signedCumulant h.param h.kernel x.1⟩
  simp only [FreeLaws.signedCumulant_boxLaw_coe, ← bondLaw_box g b K Λ]
  exact H n hn le_rfl Λ _ _ _ _ _ (h.bonds hC₁ Λ) 1 ⟨zero_le_one, le_rfl⟩ (Fin (2 * n)) (by simp)

/-- **Step 4 on the lattice** (line 1967), four points. -/
theorem exists_lattice_quartic (ha : 0 < a) (hKB : 0 ≤ KB) (hC₁ : 0 ≤ C₁) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (K : Site → ℝ) (b c g : ℝ), LatticeData a A KB C₁ K b c g →
      ∑' x : PinnedFamily Site 4, ENNReal.ofReal (|signedCumulant (freeState (ENNReal.ofReal g) b K 0) x.1 -
        6 * g * starInf (twoPoint (freeState (ENNReal.ofReal g) b K 0)) x.1| * Real.exp (c * familyNorm x.1)) ≤ ENNReal.ofReal (C * g ^ 2) := by
  obtain ⟨C, hC, H⟩ := exists_quartic a A KB C₁ ha hKB hC₁
  refine ⟨C, hC, fun K b c g h => tsum_pinned_le_of_box (m := 4) (by norm_num) h.rate
    (F := fun Λ x => signedCumulant (boxLaw (ENNReal.ofReal g) b K Λ 0) x - 6 * g * boxStar (ENNReal.ofReal g) b K Λ x)
    (Flim := fun x => signedCumulant (freeState (ENNReal.ofReal g) b K 0) x - 6 * g * starInf (twoPoint (freeState (ENNReal.ofReal g) b K 0)) x) (fun Λ => ?_)
    fun x => (FreeInequalities.tendsto_signedCumulant h.param h.kernel x.1).sub
      ((tendsto_boxStar h.param h.kernel h.rate h.pair (by norm_num) x).const_mul _)⟩
  simp only [FreeLaws.signedCumulant_boxLaw_coe, boxStar_coe (show 1 ≤ 4 by norm_num), ← bondLaw_box g b K Λ]
  exact H Λ _ _ _ _ _ (h.bonds hC₁ Λ) 1 ⟨zero_le_one, le_rfl⟩ (Fin 4) (by simp)

/-- **Step 4 on the lattice** (line 1967), six points. -/
theorem exists_lattice_sextic (ha : 0 < a) (hKB : 0 ≤ KB) (hC₁ : 0 ≤ C₁) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (K : Site → ℝ) (b c g : ℝ), LatticeData a A KB C₁ K b c g →
      ∑' x : PinnedFamily Site 6, ENNReal.ofReal (|signedCumulant (freeState (ENNReal.ofReal g) b K 0) x.1 -
        18 * g ^ 2 * ∑ B ∈ powersetCard 3 (univ : Finset (Fin 6)), pairInf (twoPoint (freeState (ENNReal.ofReal g) b K 0)) B x.1| *
          Real.exp (c * familyNorm x.1)) ≤ ENNReal.ofReal (C * g ^ 3) := by
  obtain ⟨C, hC, H⟩ := exists_sextic a A KB C₁ ha hKB hC₁
  refine ⟨C, hC, fun K b c g h => tsum_pinned_le_of_box (m := 6) (by norm_num) h.rate
    (F := fun Λ x => signedCumulant (boxLaw (ENNReal.ofReal g) b K Λ 0) x -
      18 * g ^ 2 * ∑ B ∈ powersetCard 3 (univ : Finset (Fin 6)), boxPair (ENNReal.ofReal g) b K B Λ x)
    (Flim := fun x => signedCumulant (freeState (ENNReal.ofReal g) b K 0) x -
      18 * g ^ 2 * ∑ B ∈ powersetCard 3 (univ : Finset (Fin 6)), pairInf (twoPoint (freeState (ENNReal.ofReal g) b K 0)) B x) (fun Λ => ?_)
    fun x => (FreeInequalities.tendsto_signedCumulant h.param h.kernel x.1).sub
      ((tendsto_finsetSum _ fun B _ => tendsto_boxPair h.param h.kernel h.rate h.pair (by norm_num) B x).const_mul _)⟩
  simp only [FreeLaws.signedCumulant_boxLaw_coe, boxPair_coe, ← bondLaw_box g b K Λ]
  exact H Λ _ _ _ _ _ (h.bonds hC₁ Λ) 1 ⟨zero_le_one, le_rfl⟩ (Fin 6) (by simp)

end Phi44Eps.Proofs.FixedLength
