module

public import Phi44Eps.Defs.S7.Shapes
import Phi44Eps.Proofs.S7.Flow.Signs
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Logic.Equiv.Fintype

/-!
# Sums of cumulants with one fixed point, and the join of two groups

Paper `paper/phi44eps.tex`, lines 1722–1732: the norms `|V_n|_c` of e.flow.norm, here with `c = 0`, and the estimate of the products in e.flow.tree.

* `pinnedSum μ i₀ = sup_a ∑_{x : x(i₀) = a} V(x)`, in `[0,∞]`. It depends on the number of indices only (`pinnedSum_eq`); `cumulantNorm μ m` is the sum for families of `m + 1` points.
* `tsum_join_le`: for a kernel `q` and sets `B ∪ C = I` of indices, `sup_{x₁} ∑_{x₂,…} ∑_{a,b} q(a-b) V(B ∪ {a}) V(C ∪ {b})` is at most the product of the total mass of `q` and of the two norms.
-/

@[expose] public noncomputable section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.FlowEquations

/-- `sup_a ∑_{x : x(i₀) = a} V(x)`, over the families `x` with the index type `ι`, in `[0,∞]`. -/
def pinnedSum {ι : Type} [Fintype ι] [DecidableEq ι] (μ : Measure Field) (i₀ : ι) : ℝ≥0∞ :=
  ⨆ a : Site, ∑' x : ι → Site, if x i₀ = a then ENNReal.ofReal (signedCumulant μ x) else 0

/-- The norm `sup_{x₁} ∑_{x₂,…,x_{m+1}} V(x₁,…,x_{m+1})` for families of `m + 1` points. -/
def cumulantNorm (μ : Measure Field) (m : ℕ) : ℝ≥0∞ := pinnedSum μ (none : Option (Fin m))

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {μ : Measure Field}

private theorem pinnedSum_equiv (e : κ ≃ ι) (k₀ : κ) : pinnedSum μ k₀ = pinnedSum μ (e k₀) := by
  refine iSup_congr fun a => ?_
  rw [← (Equiv.arrowCongr e.symm (Equiv.refl Site)).tsum_eq]
  refine tsum_congr fun x => ?_
  have h : (Equiv.arrowCongr e.symm (Equiv.refl Site)) x = x ∘ e := by
    funext k
    simp
  rw [h, signedCumulant_comp_equiv]
  rfl

/-- The pinned sum depends only on the number of points. -/
theorem pinnedSum_eq (i₀ : ι) {m : ℕ} (h : Fintype.card ι = m + 1) : pinnedSum μ i₀ = cumulantNorm μ m := by
  have e : Option (Fin m) ≃ ι := Fintype.equivOfCardEq (by simp [h])
  rw [cumulantNorm, pinnedSum_equiv (e.trans (Equiv.swap (e none) i₀))]
  simp

theorem tsum_pinned_le (i₀ : ι) {m : ℕ} (h : Fintype.card ι = m + 1) (a : Site) :
    ∑' x : ι → Site, (if x i₀ = a then ENNReal.ofReal (signedCumulant μ x) else 0) ≤ cumulantNorm μ m := by
  rw [← pinnedSum_eq i₀ h]
  exact le_iSup (fun a : Site => ∑' x : ι → Site, if x i₀ = a then ENNReal.ofReal (signedCumulant μ x) else 0) a

/-- A sum over a family of configurations with a common value at one index. -/
theorem tsum_comp_le {T : Type} {F : T → ι → Site} (hF : Function.Injective F) (i₀ : ι) {a : Site} (ha : ∀ t, F t i₀ = a) {m : ℕ}
    (h : Fintype.card ι = m + 1) : ∑' t, ENNReal.ofReal (signedCumulant μ (F t)) ≤ cumulantNorm μ m := by
  refine le_trans (le_of_eq (tsum_congr fun t => ?_)) ((ENNReal.tsum_comp_le_tsum_of_injective hF fun x : ι → Site =>
    if x i₀ = a then ENNReal.ofReal (signedCumulant μ x) else 0).trans (tsum_pinned_le i₀ h a))
  rw [ite_eq_left (ha t)]

/-- `∑_v q(c - v(j)) V(v) ≤ (∑ q) |V|`. -/
private theorem tsum_kernel_le (q : Site → ℝ≥0∞) (j : κ) {m : ℕ} (h : Fintype.card κ = m + 1) (c : Site) :
    ∑' v : κ → Site, q (c - v j) * ENNReal.ofReal (signedCumulant μ v) ≤ (∑' z, q z) * cumulantNorm μ m := by
  calc ∑' v : κ → Site, q (c - v j) * ENNReal.ofReal (signedCumulant μ v)
      = ∑' v : κ → Site, ∑' d : Site, q (c - d) * (if v j = d then ENNReal.ofReal (signedCumulant μ v) else 0) := by
        refine tsum_congr fun v => ?_
        rw [tsum_eq_single (v j) fun d hd => by rw [ite_eq_right (Ne.symm hd), mul_zero], ite_eq_left rfl]
    _ = ∑' d : Site, q (c - d) * ∑' v : κ → Site, (if v j = d then ENNReal.ofReal (signedCumulant μ v) else 0) := by
        rw [ENNReal.tsum_comm]
        exact tsum_congr fun d => ENNReal.tsum_mul_left
    _ ≤ ∑' d : Site, q (c - d) * cumulantNorm μ m := ENNReal.tsum_le_tsum fun d => mul_le_mul_right (tsum_pinned_le j h d) _
    _ = (∑' z, q z) * cumulantNorm μ m := by
        rw [ENNReal.tsum_mul_right]
        exact congrArg (· * _) ((Equiv.subLeft c).tsum_eq q)

omit [Fintype ι] in
/-- The join of two groups of points by a kernel (line 1729, e.flow.tree with `c = 0`). -/
theorem tsum_join_le (q : Site → ℝ≥0∞) (B C : Finset ι) (hBC : ∀ i, i ∈ B ∨ i ∈ C) {i₀ : ι} (h₀ : i₀ ∈ B) (a₀ : Site) :
    ∑' x : ι → Site, (if x i₀ = a₀ then ∑' p : Site × Site, q (p.1 - p.2) *
      (ENNReal.ofReal (signedCumulant μ (attachSite (fun i : B => x i) p.1)) * ENNReal.ofReal (signedCumulant μ (attachSite (fun i : C => x i) p.2))) else 0) ≤
      (∑' z, q z) * (cumulantNorm μ #B * cumulantNorm μ #C) := by
  let Φ : (ι → Site) × Site × Site → (Option B → Site) × (Option C → Site) := fun t =>
    (attachSite (fun i : B => t.1 i) t.2.1, attachSite (fun i : C => t.1 i) t.2.2)
  have hΦ : Function.Injective Φ := by
    rintro ⟨x, a, b⟩ ⟨y, a', b'⟩ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    refine Prod.ext (funext fun i => ?_) (Prod.ext (congrFun h1 none) (congrFun h2 none))
    rcases hBC i with hi | hi
    · exact congrFun h1 (some ⟨i, hi⟩)
    · exact congrFun h2 (some ⟨i, hi⟩)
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
    _ ≤ ∑' w, f w := ENNReal.tsum_comp_le_tsum_of_injective hΦ f
    _ ≤ ∑' u : Option B → Site, (if u (some ⟨i₀, h₀⟩) = a₀ then ENNReal.ofReal (signedCumulant μ u) else 0) * ((∑' z, q z) * cumulantNorm μ #C) := by
        rw [ENNReal.tsum_prod']
        refine ENNReal.tsum_le_tsum fun u => ?_
        simp only [f]
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul_right (tsum_kernel_le q none (by simp) _) _
    _ ≤ cumulantNorm μ #B * ((∑' z, q z) * cumulantNorm μ #C) := by
        rw [ENNReal.tsum_mul_right]
        exact mul_le_mul_left (tsum_pinned_le _ (by simp) a₀) _
    _ = _ := by ring

/-- The same for the products in e.flow.insertion: the fixed point is in `B` or in `Bᶜ`, and the kernel is even. -/
theorem tsum_pair_le {q : Site → ℝ≥0∞} (hq : ∀ z, q (-z) = q z) (B : Finset ι) (i₀ : ι) (a₀ : Site) :
    ∑' x : ι → Site, (if x i₀ = a₀ then ∑' p : Site × Site, q (p.1 - p.2) *
      (ENNReal.ofReal (signedCumulant μ (attachSite (fun i : B => x i) p.1)) *
        ENNReal.ofReal (signedCumulant μ (attachSite (fun i : (Bᶜ : Finset ι) => x i) p.2))) else 0) ≤
      (∑' z, q z) * (cumulantNorm μ #B * cumulantNorm μ #Bᶜ) := by
  by_cases h : i₀ ∈ B
  · exact tsum_join_le q B Bᶜ (fun i => by simp [em]) h a₀
  · have h1 := tsum_join_le (μ := μ) q Bᶜ B (fun i => by simp [em']) (mem_compl.2 h) a₀
    rw [mul_comm (cumulantNorm μ #Bᶜ)] at h1
    refine le_trans (le_of_eq (tsum_congr fun x => ?_)) h1
    refine congrArg (fun r => if x i₀ = a₀ then r else 0) ?_
    rw [← (Equiv.prodComm Site Site).tsum_eq]
    refine tsum_congr fun p => ?_
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    rw [← hq, neg_sub, mul_comm (ENNReal.ofReal _)]

end Phi44Eps.Proofs.FlowEquations
