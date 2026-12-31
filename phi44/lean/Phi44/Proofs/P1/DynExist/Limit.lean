module

public import Phi44.Proofs.P1.DynExist.Smallness
public import Phi44.Proofs.P1.DynExist.SubseqLimit

/-!
# The limit of the tori (proof of Lemma 13.1, line 4469)

Along a subsequence the periodic extensions of the torus solutions converge, uniformly on `[0, T]` for every `T` and at every site,
almost surely; the limit `Y` has continuous paths and starts at the critical initial field.
-/

@[expose] public section

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Topology

namespace Phi44.Proofs.DynExist

variable {Ω : Type*} [MeasurableSpace Ω] {L : ℕ → ℕ} [∀ M, NeZero (L M)]
  {P : Measure Ω} {ξ : (ℝ × Site → ℝ) → Ω → ℝ} {lam : ℕ → ℝ} {g : ℝ}
  {φT : (M : ℕ) → ℝ → Ω → TorusField (L M)} {C : ℝ}

/-- The initial fields converge to `φ₀` in `L²` at every site. -/
def InitialConverges (P : Measure Ω) (φ₀ : Ω → Field) (φT : (M : ℕ) → ℝ → Ω → TorusField (L M)) : Prop :=
  ∀ y : Site, Tendsto (fun M => ∫⁻ ω, ENNReal.ofReal ((φ₀ ω y - ext (L M) (φT M) 0 ω y) ^ 2) ∂P) atTop (𝓝 0)

theorem InitialConverges.pair {φ₀ : Ω → Field} (hm : ∀ y, AEMeasurable (fun ω => φ₀ ω y) P)
    (hT : TorusSys P ξ lam g φT C) (h : InitialConverges P φ₀ φT) (y : Site) :
    Tendsto (fun p : ℕ × ℕ => ∫⁻ ω, ENNReal.ofReal
      ((ext (L p.1) (φT p.1) 0 ω y - ext (L p.2) (φT p.2) 0 ω y) ^ 2) ∂P) atTop (𝓝 0) := by
  have h1 := (h y).comp tendsto_fst_atTop
  have h2 := (h y).comp tendsto_snd_atTop
  have h3 := (ENNReal.Tendsto.const_mul h1 (Or.inr (by simp : (2 : ℝ≥0∞) ≠ ⊤))).add
    (ENNReal.Tendsto.const_mul h2 (Or.inr (by simp : (2 : ℝ≥0∞) ≠ ⊤)))
  simp only [mul_zero, add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun p => bot_le) (fun p => ?_)
  have hp : ∀ ω, ENNReal.ofReal ((ext (L p.1) (φT p.1) 0 ω y - ext (L p.2) (φT p.2) 0 ω y) ^ 2) ≤
      2 * ENNReal.ofReal ((φ₀ ω y - ext (L p.1) (φT p.1) 0 ω y) ^ 2) +
        2 * ENNReal.ofReal ((φ₀ ω y - ext (L p.2) (φT p.2) 0 ω y) ^ 2) := fun ω => by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [sq_nonneg (φ₀ ω y - ext (L p.1) (φT p.1) 0 ω y + (φ₀ ω y - ext (L p.2) (φT p.2) 0 ω y))]
  refine (lintegral_mono hp).trans ?_
  have hm1 : AEMeasurable (fun ω => ENNReal.ofReal ((φ₀ ω y - ext (L p.1) (φT p.1) 0 ω y) ^ 2)) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable (((hm y).sub (hT.aemeasurable_ext p.1 le_rfl y)).pow_const 2)
  rw [lintegral_add_left' (hm1.const_mul 2), lintegral_const_mul' _ _ (by simp),
    lintegral_const_mul' _ _ (by simp)]
  exact le_rfl

theorem eventually_mem_torusBox (L : ℕ) {x : Site} (h : 2 * (siteDistOne x 0 + 1) ≤ L) : x ∈ torusBox L := by
  rw [mem_torusBox]
  intro k
  have hx : (x k - 0).natAbs ≤ siteDistOne x 0 :=
    Finset.single_le_sum (f := fun j => (x j - (0 : Site) j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  constructor <;> omega

/-- **The limit of the tori.** Along a subsequence the periodic extensions converge, uniformly on `[0, T]`, almost surely. -/
theorem TorusSys.exists_limit (h : TorusSys P ξ lam g φT C) (hwalk : WalkBounds.Stmt) (hg : 0 ≤ g) {c : ℝ}
    (hlam : Tendsto lam atTop (𝓝 c)) (hL : Tendsto L atTop atTop) {φ₀ : Ω → Field}
    (hm : ∀ y, AEMeasurable (fun ω => φ₀ ω y) P) (hφ0 : InitialConverges P φ₀ φT) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ ∀ᵐ ω ∂P, ∀ x (T : ℕ),
      TendstoUniformlyOn (fun j t => ext (L (m j)) (φT (m j)) t ω x)
        (fun t => limUnder atTop fun j => ext (L (m j)) (φT (m j)) t ω x) atTop (Set.Icc (0 : ℝ) T) := by
  have hN : ∀ x : Site, ∃ N : ℕ, ∀ M ≥ N, x ∈ torusBox (L M) := fun x => by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hL.eventually_ge_atTop (2 * (siteDistOne x 0 + 1)))
    exact ⟨N, fun M hM => eventually_mem_torusBox _ (hN M hM)⟩
  choose N hN using hN
  refine exists_subseq_uniform (fun M t ω x => ext (L M) (φT M) t ω x)
    (fun x T M M' ω => Rpath φT lam M M' x (T : ℝ) ω) N
    (fun x T M M' => h.aemeasurable_Rpath M M' x (Nat.cast_nonneg T)) ?_ ?_
  · intro x T M M' hNM hMM'
    filter_upwards [sup_le_Rpath hwalk hg h.sol (h.mono M M' hMM') (Nat.cast_nonneg T)] with ω hω t ht
    exact hω x (hN x M hNM) t ht
  · intro x T ε hε
    exact h.small hlam hL (fun y => hφ0.pair hm h y) x (Nat.cast_nonneg T) hε

end Phi44.Proofs.DynExist
