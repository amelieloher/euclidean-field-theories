module

public import Phi44Eps.Defs.S7.Shapes
public import Phi44Eps.Proofs.S7.Flow.PinnedSums
import Phi44Eps.Proofs.S7.Flow.Box
import Phi44Eps.Proofs.S7.Flow.Signs
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# The sums of the joins, exactly

Paper `paper/phi44eps.tex`, line 1752 ("We sum it over `x`, and we sum the equation for `n = 2` over `x₂,x₃,x₄`"). For a law with translation invariant cumulants the sum of the cumulants with one fixed point
depends neither on the point nor on its index (`tsum_fixed`). So the estimate `FlowEquations.tsum_pair_le` of the joins is an equality: with a kernel of total mass one the sum of `V(B ∪ {a}) V((I∖B) ∪ {b})`
over `x₂,…,x_m`, `a`, `b` is the product of the two sums of cumulants (`tsum_pairs`).
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.FlowRunning

open FlowEquations

/-- The signed cumulants are invariant under translations. -/
@[expose] def IsInvariant (μ : Measure Field) : Prop :=
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (x : κ → Site) (a : Site), signedCumulant μ (fun i => x i + a) = signedCumulant μ x

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {μ : Measure Field}

/-- The sum of the cumulants over the families with one fixed point. -/
theorem tsum_fixed (hμ : IsInvariant μ) (i₀ : ι) {m : ℕ} (h : Fintype.card ι = m + 1) (a : Site) :
    ∑' x : ι → Site, (if x i₀ = a then ENNReal.ofReal (signedCumulant μ x) else 0) = cumulantNorm μ m := by
  have h1 (a : Site) : ∑' x : ι → Site, (if x i₀ = a then ENNReal.ofReal (signedCumulant μ x) else 0) =
      ∑' x : ι → Site, (if x i₀ = 0 then ENNReal.ofReal (signedCumulant μ x) else 0) := by
    rw [← (Equiv.addRight fun _ : ι => a).tsum_eq]
    refine tsum_congr fun x => ?_
    have h2 := hμ ι x a
    simp only [Equiv.coe_addRight, Pi.add_apply, add_eq_right]
    exact congrArg (fun r => if x i₀ = 0 then ENNReal.ofReal r else 0) h2
  rw [← pinnedSum_eq i₀ h, pinnedSum]
  simp only [h1, iSup_const]

private theorem tsum_kernel (hμ : IsInvariant μ) (q : Site → ℝ≥0∞) (j : κ) {m : ℕ} (h : Fintype.card κ = m + 1) (c : Site) :
    ∑' v : κ → Site, q (c - v j) * ENNReal.ofReal (signedCumulant μ v) = (∑' z, q z) * cumulantNorm μ m := by
  calc ∑' v : κ → Site, q (c - v j) * ENNReal.ofReal (signedCumulant μ v)
      = ∑' v : κ → Site, ∑' d : Site, q (c - d) * (if v j = d then ENNReal.ofReal (signedCumulant μ v) else 0) := by
        refine tsum_congr fun v => ?_
        rw [tsum_eq_single (v j) fun d hd => by rw [ite_eq_right (Ne.symm hd), mul_zero], ite_eq_left rfl]
    _ = ∑' d : Site, q (c - d) * ∑' v : κ → Site, (if v j = d then ENNReal.ofReal (signedCumulant μ v) else 0) := by
        rw [ENNReal.tsum_comm]
        exact tsum_congr fun d => ENNReal.tsum_mul_left
    _ = ∑' d : Site, q (c - d) * cumulantNorm μ m := tsum_congr fun d => by rw [tsum_fixed hμ j h d]
    _ = (∑' z, q z) * cumulantNorm μ m := by
        rw [ENNReal.tsum_mul_right]
        exact congrArg (· * _) ((Equiv.subLeft c).tsum_eq q)

omit [Fintype ι] in
private theorem tsum_join (hμ : IsInvariant μ) (q : Site → ℝ≥0∞) (B C : Finset ι) (hBC : ∀ i, i ∈ B ∨ i ∈ C) (hd : ∀ i ∈ C, i ∉ B) {i₀ : ι} (h₀ : i₀ ∈ B) (a₀ : Site) :
    ∑' x : ι → Site, (if x i₀ = a₀ then ∑' p : Site × Site, q (p.1 - p.2) *
      (ENNReal.ofReal (signedCumulant μ (attachSite (fun i : B => x i) p.1)) * ENNReal.ofReal (signedCumulant μ (attachSite (fun i : C => x i) p.2))) else 0) =
      (∑' z, q z) * (cumulantNorm μ #B * cumulantNorm μ #C) := by
  let Φ : (ι → Site) × Site × Site → (Option B → Site) × (Option C → Site) := fun t =>
    (attachSite (fun i : B => t.1 i) t.2.1, attachSite (fun i : C => t.1 i) t.2.2)
  have hΦ : Function.Bijective Φ := by
    constructor
    · rintro ⟨x, a, b⟩ ⟨y, a', b'⟩ h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      refine Prod.ext (funext fun i => ?_) (Prod.ext (congrFun h1 none) (congrFun h2 none))
      rcases hBC i with hi | hi
      · exact congrFun h1 (some ⟨i, hi⟩)
      · exact congrFun h2 (some ⟨i, hi⟩)
    · rintro ⟨u, v⟩
      refine ⟨(fun i => if h : i ∈ B then u (some ⟨i, h⟩) else v (some ⟨i, (hBC i).resolve_left h⟩), u none, v none), Prod.ext (funext fun o => ?_) (funext fun o => ?_)⟩
      · rcases o with _ | ⟨i, hi⟩
        · rfl
        · exact dite_eq_left hi
      · rcases o with _ | ⟨i, hi⟩
        · rfl
        · exact dite_eq_right (hd i hi)
  let f : (Option B → Site) × (Option C → Site) → ℝ≥0∞ := fun w =>
    (if w.1 (some ⟨i₀, h₀⟩) = a₀ then ENNReal.ofReal (signedCumulant μ w.1) else 0) * (q (w.1 none - w.2 none) * ENNReal.ofReal (signedCumulant μ w.2))
  calc _ = ∑' t, f (Φ t) := by
        rw [ENNReal.tsum_prod']
        refine tsum_congr fun x => ?_
        by_cases hx : x i₀ = a₀
        · rw [ite_eq_left hx]
          refine tsum_congr fun p => ?_
          simp only [f, Φ, attachSite, Option.elim, hx, ite_true]
          ring
        · rw [ite_eq_right hx]
          simp [f, Φ, attachSite, hx]
    _ = ∑' w, f w := (Equiv.ofBijective Φ hΦ).tsum_eq f
    _ = ∑' u : Option B → Site, (if u (some ⟨i₀, h₀⟩) = a₀ then ENNReal.ofReal (signedCumulant μ u) else 0) * ((∑' z, q z) * cumulantNorm μ #C) := by
        rw [ENNReal.tsum_prod']
        refine tsum_congr fun u => ?_
        simp only [f]
        rw [ENNReal.tsum_mul_left, tsum_kernel hμ q none (m := #C) (by simp)]
    _ = cumulantNorm μ #B * ((∑' z, q z) * cumulantNorm μ #C) := by
        rw [ENNReal.tsum_mul_right, tsum_fixed hμ _ (m := #B) (by simp) a₀]
    _ = _ := by ring

private theorem tsum_pair (hμ : IsInvariant μ) {q : Site → ℝ≥0∞} (hq : ∀ z, q (-z) = q z) (B : Finset ι) (i₀ : ι) (a₀ : Site) :
    ∑' x : ι → Site, (if x i₀ = a₀ then ∑' p : Site × Site, q (p.1 - p.2) *
      (ENNReal.ofReal (signedCumulant μ (attachSite (fun i : B => x i) p.1)) *
        ENNReal.ofReal (signedCumulant μ (attachSite (fun i : (Bᶜ : Finset ι) => x i) p.2))) else 0) =
      (∑' z, q z) * (cumulantNorm μ #B * cumulantNorm μ #Bᶜ) := by
  by_cases h : i₀ ∈ B
  · exact tsum_join hμ q B Bᶜ (fun i => by simp [em]) (fun i hi => mem_compl.1 hi) h a₀
  · have h1 := tsum_join hμ q Bᶜ B (fun i => by simp [em']) (fun i hi => by simpa using hi) (mem_compl.2 h) a₀
    rw [mul_comm (cumulantNorm μ #Bᶜ)] at h1
    refine Eq.trans (tsum_congr fun x => ?_) h1
    refine congrArg (fun r => if x i₀ = a₀ then r else 0) ?_
    rw [← (Equiv.prodComm Site Site).tsum_eq]
    refine tsum_congr fun p => ?_
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    rw [← hq, neg_sub, mul_comm (ENNReal.ofReal _)]

/-- A sum over the families with first point `0` as a sum over all families. -/
theorem tsum_pinnedFamily {m : ℕ} (hm : 0 < m) (f : (Fin m → Site) → ℝ≥0∞) :
    ∑' x : PinnedFamily Site m, f x.1 = ∑' x : Fin m → Site, if x ⟨0, hm⟩ = 0 then f x else 0 := by
  have h := tsum_subtype {x : Fin m → Site | ∀ i, i.val = 0 → x i = 0} f
  refine h.trans (tsum_congr fun x => ?_)
  have h1 : x ∈ {x : Fin m → Site | ∀ i, i.val = 0 → x i = 0} ↔ x ⟨0, hm⟩ = 0 :=
    ⟨fun h => h _ rfl, fun h i hi => by rwa [show i = ⟨0, hm⟩ from Fin.ext hi]⟩
  by_cases hx : x ⟨0, hm⟩ = 0
  · rw [Set.indicator_of_mem (h1.2 hx), ite_eq_left hx]
  · rw [Set.indicator_of_notMem (fun h => hx (h1.1 h)), ite_eq_right hx]

/-- **The sum of the products in e.flow.insertion**, for an even kernel `q ≥ 0`. -/
theorem tsum_pairs (hμ : IsInvariant μ) (h0 : ∀ (κ : Type) [Fintype κ] [DecidableEq κ], Even (Fintype.card κ) → 0 < Fintype.card κ → ∀ x : κ → Site, 0 ≤ signedCumulant μ x)
    {q : Site → ℝ} (hq0 : ∀ z, 0 ≤ q z) (hq : ∀ z, q (-z) = q z) {n : ℕ} (hn : 1 ≤ n) :
    ∑' t : PinnedFamily Site (2 * n) × Site × Site, ENNReal.ofReal (q (t.2.1 - t.2.2) * insertionPairs μ t.1.1 t.2.1 t.2.2) =
      ∑ B : Finset (Fin (2 * n)) with Odd #B, (∑' z, ENNReal.ofReal (q z)) * (cumulantNorm μ #B * cumulantNorm μ #Bᶜ) := by
  have hm : 0 < 2 * n := by omega
  have h2 : Even (Fintype.card (Fin (2 * n))) := by simp
  have e (x : Fin (2 * n) → Site) (p : Site × Site) : ENNReal.ofReal (q (p.1 - p.2) * insertionPairs μ x p.1 p.2) =
      ∑ B : Finset (Fin (2 * n)) with Odd #B, ENNReal.ofReal (q (p.1 - p.2)) * (ENNReal.ofReal (signedCumulant μ (attachSite (fun i : B => x i) p.1)) *
        ENNReal.ofReal (signedCumulant μ (attachSite (fun i : (Bᶜ : Finset (Fin (2 * n))) => x i) p.2))) := by
    have h1 {B : Finset (Fin (2 * n))} (hB : B ∈ ({B | Odd #B} : Finset (Finset (Fin (2 * n))))) :=
      h0 (Option B) (even_card_option (mem_filter.1 hB).2 (Fintype.card_coe B)) (by simp)
    have h3 {B : Finset (Fin (2 * n))} (hB : B ∈ ({B | Odd #B} : Finset (Finset (Fin (2 * n))))) :=
      h0 (Option (Bᶜ : Finset (Fin (2 * n)))) (even_card_option (odd_compl h2 (mem_filter.1 hB).2) (Fintype.card_coe _)) (by simp)
    rw [ENNReal.ofReal_mul (hq0 _), insertionPairs, ENNReal.ofReal_sum_of_nonneg fun B hB => mul_nonneg (h1 hB _) (h3 hB _), mul_sum]
    exact sum_congr rfl fun B hB => by rw [ENNReal.ofReal_mul (h1 hB _)]
  rw [ENNReal.tsum_prod']
  simp only [e]
  rw [tsum_pinnedFamily hm fun x => ∑' p : Site × Site, ∑ B : Finset (Fin (2 * n)) with Odd #B, ENNReal.ofReal (q (p.1 - p.2)) *
    (ENNReal.ofReal (signedCumulant μ (attachSite (fun i : B => x i) p.1)) * ENNReal.ofReal (signedCumulant μ (attachSite (fun i : (Bᶜ : Finset (Fin (2 * n))) => x i) p.2)))]
  have e1 (x : Fin (2 * n) → Site) : (if x ⟨0, hm⟩ = 0 then ∑' p : Site × Site, ∑ B : Finset (Fin (2 * n)) with Odd #B, ENNReal.ofReal (q (p.1 - p.2)) *
      (ENNReal.ofReal (signedCumulant μ (attachSite (fun i : B => x i) p.1)) * ENNReal.ofReal (signedCumulant μ (attachSite (fun i : (Bᶜ : Finset (Fin (2 * n))) => x i) p.2))) else 0) =
      ∑ B : Finset (Fin (2 * n)) with Odd #B, if x ⟨0, hm⟩ = 0 then ∑' p : Site × Site, ENNReal.ofReal (q (p.1 - p.2)) *
        (ENNReal.ofReal (signedCumulant μ (attachSite (fun i : B => x i) p.1)) * ENNReal.ofReal (signedCumulant μ (attachSite (fun i : (Bᶜ : Finset (Fin (2 * n))) => x i) p.2))) else 0 := by
    split_ifs
    · exact Summable.tsum_finsetSum fun _ _ => ENNReal.summable
    · exact sum_const_zero.symm
  simp only [e1]
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  exact sum_congr rfl fun B _ => tsum_pair hμ (q := fun z => ENNReal.ofReal (q z)) (fun z => by rw [hq]) B _ 0

end Phi44Eps.Proofs.FlowRunning
