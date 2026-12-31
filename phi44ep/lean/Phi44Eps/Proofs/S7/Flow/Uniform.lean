module

public import Phi44Eps.Defs.S7.Shapes
public import Phi44Eps.Proofs.S7.Flow.PinnedSums
import Phi44Eps.Proofs.S7.Flow.Box
import Phi44Eps.Proofs.S7.Flow.Signs
import Phi44Eps.Proofs.S7.Flow.TwoPoint
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# The norms of the cumulants are bounded, uniformly in the box

Paper `paper/phi44eps.tex`, lines 1722–1738 (Step 2), with the weight `c = 0`. The inequality e.flow.tree is linear in `|V_n|` once the functions of smaller order are known. Grönwall's inequality is used in the
discrete form: the products increase with `s`, so over a step `[s,t]` they are at most those at `t`, and for a short step the term with `|V_n|(t)` is absorbed. The number of steps does not depend on the box.

* `exists_box_bound`: for the kernels `J + sq`, `0 ≤ s ≤ s₁`, if `s₁ |V₁| ∑ q < 1` for the free state with the kernel `J`.
* `free_norm_ne_top`: hence the norms of the free state with the kernel `J + s₁q` are finite.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.FlowEquations

variable {g : ℝ≥0∞} {b : ℝ}

/-- `J + sq` is an interaction kernel. -/
theorem isInteractionKernel_add {J q : Site → ℝ} (hJ : IsInteractionKernel J) (hq : ∀ z, 0 ≤ q z) (hqe : ∀ z, q (-z) = q z) (hqs : Summable q) {s : ℝ}
    (hs : 0 ≤ s) : IsInteractionKernel fun z => J z + s * q z :=
  ⟨fun x => by simp only [hJ.1, hqe], fun x hx => add_nonneg (hJ.2.1 x hx) (mul_nonneg hs (hq x)), hJ.2.2.add (hqs.mul_left s)⟩

theorem cumulantNorm_mono {μ ν : Measure Field} {m : ℕ} (h : ∀ x : Option (Fin m) → Site, signedCumulant μ x ≤ signedCumulant ν x) :
    cumulantNorm μ m ≤ cumulantNorm ν m := by
  refine iSup_mono fun a => ENNReal.tsum_le_tsum fun x => ?_
  split_ifs
  · exact ENNReal.ofReal_le_ofReal (h x)
  · exact le_rfl

private theorem even_card {m : ℕ} (hm : Odd m) : Even (Fintype.card (Option (Fin m))) := even_card_option hm (Fintype.card_fin m)

/-- One step of e.flow.tree for the norms. -/
private theorem norm_step (hgb : IsFerroParam g b) {J q : Site → ℝ} (hJ : IsInteractionKernel J) (hq : ∀ z, 0 ≤ q z) (hqe : ∀ z, q (-z) = q z)
    (hqs : Summable q) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (Λ : Finset Site) {m : ℕ} (hm : Odd m) :
    cumulantNorm (boxLaw g b (fun z => J z + t * q z) Λ 0) m ≤ cumulantNorm (boxLaw g b (fun z => J z + s * q z) Λ 0) m +
      ENNReal.ofReal ((t - s) / 2) * ∑ B : Finset (Option (Fin m)) with Odd #B, (∑' z, ENNReal.ofReal (q z)) *
        (cumulantNorm (boxLaw g b (fun z => J z + t * q z) Λ 0) #B * cumulantNorm (boxLaw g b (fun z => J z + t * q z) Λ 0) #Bᶜ) := by
  refine iSup_le fun a => ?_
  have hd (t : ℝ) (z : Site) : HasDerivAt (fun t => J z + t * q z) (q z) t := by
    simpa using ((hasDerivAt_id t).mul_const (q z)).const_add (J z)
  have h1 (x : Option (Fin m) → Site) := box_step hgb hq hd hst (fun r hr => isInteractionKernel_add hJ hq hqe hqs (hs.trans hr.1)) Λ (even_card hm) (by simp) x
  set ν := boxLaw g b (fun z => J z + t * q z) Λ 0
  set μ := boxLaw g b (fun z => J z + s * q z) Λ 0
  let T (B : Finset (Option (Fin m))) (x : Option (Fin m) → Site) : ℝ≥0∞ := ∑' p : Site × Site, ENNReal.ofReal (q (p.1 - p.2)) *
        (ENNReal.ofReal (signedCumulant ν (attachSite (fun i : B => x i) p.1)) *
          ENNReal.ofReal (signedCumulant ν (attachSite (fun i : (Bᶜ : Finset (Option (Fin m))) => x i) p.2)))
  calc ∑' x : Option (Fin m) → Site, (if x none = a then ENNReal.ofReal (signedCumulant ν x) else 0)
      ≤ ∑' x : Option (Fin m) → Site, ((if x none = a then ENNReal.ofReal (signedCumulant μ x) else 0) +
          ENNReal.ofReal ((t - s) / 2) * ∑ B : Finset (Option (Fin m)) with Odd #B, if x none = a then T B x else 0) := by
        refine ENNReal.tsum_le_tsum fun x => ?_
        by_cases hx : x none = a
        · simp only [hx, ite_true]
          exact h1 x
        · simp [hx]
    _ = ∑' x : Option (Fin m) → Site, (if x none = a then ENNReal.ofReal (signedCumulant μ x) else 0) +
          ENNReal.ofReal ((t - s) / 2) * ∑ B : Finset (Option (Fin m)) with Odd #B, ∑' x : Option (Fin m) → Site, if x none = a then T B x else 0 := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    _ ≤ _ := by
        refine add_le_add (le_iSup (fun a => ∑' x : Option (Fin m) → Site, if x none = a then ENNReal.ofReal (signedCumulant μ x) else 0) a)
          (mul_le_mul_right (sum_le_sum fun B _ => ?_) _)
        exact tsum_pair_le (q := fun z => ENNReal.ofReal (q z)) (fun z => by rw [hqe]) B none a

/-- The products with the norm of order `m` are linear in it, the others contain smaller orders only. -/
private theorem pair_le {N C : ℕ → ℝ≥0∞} {m : ℕ} (hm : Odd m) (hC : ∀ k < m, Odd k → N k ≤ C k) (hm1 : m ≠ 1) {B : Finset (Option (Fin m))}
    (hB : Odd #B) : N #B * N #Bᶜ ≤ C 1 * N m + (∑ k ∈ range m, C k) * ∑ k ∈ range m, C k := by
  have hcard : #B + #Bᶜ = m + 1 := by rw [card_add_card_compl]; simp
  have hB' : Odd #Bᶜ := odd_compl (even_card hm) hB
  have h1m : 1 < m := lt_of_le_of_ne hm.pos (Ne.symm hm1)
  have hle {k : ℕ} (hk : k < m) (h : Odd k) : N k ≤ ∑ k ∈ range m, C k := (hC k hk h).trans (single_le_sum (f := C) (fun _ _ => zero_le) (mem_range.2 hk))
  have h0 := hB.pos
  have h0' := hB'.pos
  by_cases h1 : #B = 1
  · have h2 : #Bᶜ = m := by omega
    rw [h1, h2]
    exact (mul_le_mul_left (hC 1 h1m odd_one) _).trans le_self_add
  · by_cases h2 : #Bᶜ = 1
    · have h3 : #B = m := by omega
      rw [h2, h3, mul_comm]
      exact (mul_le_mul_left (hC 1 h1m odd_one) _).trans le_self_add
    · exact (mul_le_mul' (hle (by omega) hB) (hle (by omega) hB')).trans le_add_self

/-- **The uniform bound in finite boxes** (Step 2, line 1722). -/
theorem exists_box_bound (hgb : IsFerroParam g b) {J q : Site → ℝ} (hJ : IsInteractionKernel J) (hq : ∀ z, 0 ≤ q z) (hqe : ∀ z, q (-z) = q z)
    (hqs : Summable q) {s₁ : ℝ} (hs₁ : 0 ≤ s₁) (hfin : ∀ m, Odd m → cumulantNorm (freeState g b J 0) m ≠ ⊤)
    (hθ : cumulantNorm (freeState g b J 0) 1 * (ENNReal.ofReal s₁ * ∑' z, ENNReal.ofReal (q z)) < 1) (m : ℕ) (hm : Odd m) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (Λ : Finset Site), ∀ s ∈ Set.Icc 0 s₁, cumulantNorm (boxLaw g b (fun z => J z + s * q z) Λ 0) m ≤ C := by
  have hbox (Λ : Finset Site) {m : ℕ} (hm : Odd m) : cumulantNorm (boxLaw g b J Λ 0) m ≤ cumulantNorm (freeState g b J 0) m :=
    cumulantNorm_mono fun x => box_le_free hgb hJ hJ (fun _ => le_rfl) Λ (even_card hm) (by simp) x
  have hQ : ∑' z, ENNReal.ofReal (q z) ≠ ⊤ := hqs.tsum_ofReal_ne_top
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  by_cases hm1 : m = 1
  · subst hm1
    set X := cumulantNorm (freeState g b J 0) 1
    set θ := X * (ENNReal.ofReal s₁ * ∑' z, ENNReal.ofReal (q z))
    refine ⟨(1 - θ)⁻¹ * X, ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hθ).ne') (hfin 1 odd_one), fun Λ s hs => ?_⟩
    have e : ∑' z, ENNReal.ofReal (J z + s * q z - J z) = ENNReal.ofReal s * ∑' z, ENNReal.ofReal (q z) := by
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun z => by rw [add_sub_cancel_left, ENNReal.ofReal_mul hs.1]
    have hle : X * ∑' z, ENNReal.ofReal (J z + s * q z - J z) ≤ θ := by
      rw [e]
      exact mul_le_mul_right (mul_le_mul_left (ENNReal.ofReal_le_ofReal hs.2) _) _
    refine (box_norm_one_le hgb (isInteractionKernel_add hJ hq hqe hqs hs.1) hJ (fun z => le_add_of_nonneg_right (mul_nonneg hs.1 (hq z))) Λ
      (hbox Λ odd_one) (hle.trans_lt hθ)).trans ?_
    exact mul_le_mul_left (ENNReal.inv_le_inv.2 (tsub_le_tsub_left hle 1)) _
  -- the constants of the smaller orders
  choose! C hCt hC using ih
  set S := ∑ k ∈ (range m).filter Odd, C k with hS
  have hSt : S ≠ ⊤ := (ENNReal.sum_lt_top.2 fun k hk => (hCt k (mem_range.1 (mem_filter.1 hk).1) (mem_filter.1 hk).2).lt_top).ne
  let C' : ℕ → ℝ≥0∞ := fun k => if Odd k then C k else 0
  have hS' : ∑ k ∈ range m, C' k = S := by rw [hS, sum_filter]
  have h1m : 1 < m := lt_of_le_of_ne hm.pos (Ne.symm hm1)
  set P : ℝ≥0∞ := ((#{B : Finset (Option (Fin m)) | Odd #B} : ℕ) : ℝ≥0∞) with hP
  set Q := ∑' z, ENNReal.ofReal (q z)
  set κ := P * (Q * C 1) with hκ
  set E := P * (Q * (S * S)) with hE
  have hPt : P ≠ ⊤ := ENNReal.natCast_ne_top _
  have hκt : κ ≠ ⊤ := ENNReal.mul_ne_top hPt (ENNReal.mul_ne_top hQ (hCt 1 h1m odd_one))
  have hEt : E ≠ ⊤ := ENNReal.mul_ne_top hPt (ENNReal.mul_ne_top hQ (ENNReal.mul_ne_top hSt hSt))
  -- one step
  have hstep (Λ : Finset Site) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ s₁) (hκ2 : (t - s) * κ.toReal ≤ 1) :
      cumulantNorm (boxLaw g b (fun z => J z + t * q z) Λ 0) m ≤
        (1 - 2⁻¹ : ℝ≥0∞)⁻¹ * (cumulantNorm (boxLaw g b (fun z => J z + s * q z) Λ 0) m + ENNReal.ofReal s₁ * E) := by
    refine le_of_absorb (cumulantNorm_box_ne_top g b _ Λ m) (ENNReal.inv_lt_one.2 ENNReal.one_lt_two) ?_
    refine (norm_step hgb hJ hq hqe hqs hs hst Λ hm).trans ?_
    set N := cumulantNorm (boxLaw g b (fun z => J z + t * q z) Λ 0)
    have hN : ∀ k < m, Odd k → N k ≤ C' k := fun k hk hk2 => by
      simp only [C', hk2, ite_true]
      exact hC k hk hk2 Λ t ⟨hs.trans hst, ht⟩
    have h1 : ∑ B : Finset (Option (Fin m)) with Odd #B, Q * (N #B * N #Bᶜ) ≤ κ * N m + E := by
      calc _ ≤ ∑ B : Finset (Option (Fin m)) with Odd #B, Q * (C 1 * N m + S * S) := by
            refine sum_le_sum fun B hB => mul_le_mul_right ?_ _
            have h := pair_le hm hN hm1 (mem_filter.1 hB).2
            rw [hS'] at h
            simpa only [C', odd_one, ite_true] using h
        _ = _ := by
            rw [sum_const, nsmul_eq_mul, ← hP, hκ, hE]
            ring
    have h2 : ENNReal.ofReal ((t - s) / 2) * κ ≤ 2⁻¹ := by
      rw [← ENNReal.ofReal_toReal hκt, ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos two_pos]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have h3 : ENNReal.ofReal ((t - s) / 2) ≤ ENNReal.ofReal s₁ := ENNReal.ofReal_le_ofReal (by linarith)
    calc _ ≤ cumulantNorm (boxLaw g b (fun z => J z + s * q z) Λ 0) m + ENNReal.ofReal ((t - s) / 2) * (κ * N m + E) :=
          add_le_add le_rfl (mul_le_mul_right h1 _)
      _ = cumulantNorm (boxLaw g b (fun z => J z + s * q z) Λ 0) m + ENNReal.ofReal ((t - s) / 2) * E + ENNReal.ofReal ((t - s) / 2) * κ * N m := by ring
      _ ≤ _ := add_le_add (add_le_add le_rfl (mul_le_mul_left h3 _)) (mul_le_mul_left h2 _)
  -- finitely many steps
  obtain ⟨n, hn⟩ := exists_nat_ge (s₁ * κ.toReal + 1)
  have hκ0 : 0 ≤ κ.toReal := ENNReal.toReal_nonneg
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn
  let U : ℕ → ℝ≥0∞ := fun k => Nat.rec (cumulantNorm (freeState g b J 0) m) (fun _ u => (1 - 2⁻¹ : ℝ≥0∞)⁻¹ * (u + ENNReal.ofReal s₁ * E)) k
  have hUt (k : ℕ) : U k ≠ ⊤ := by
    induction k with
    | zero => exact hfin m hm
    | succ k ih =>
      refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (tsub_pos_of_lt (ENNReal.inv_lt_one.2 ENNReal.one_lt_two)).ne') ?_
      exact ENNReal.add_ne_top.2 ⟨ih, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hEt⟩
  refine ⟨U n, hUt n, fun Λ s hs => ?_⟩
  have hk : ∀ k ≤ n, cumulantNorm (boxLaw g b (fun z => J z + (k * (s / n) : ℝ) * q z) Λ 0) m ≤ U k := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Nat.cast_zero, zero_mul, add_zero]
      exact hbox Λ hm
    | succ k ih =>
      intro hk
      have hd : 0 ≤ s / n := div_nonneg hs.1 hn0.le
      have hk' : ((k + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hk
      refine (hstep Λ (s := k * (s / n)) (by positivity) ?_ ?_ ?_).trans (mul_le_mul_right (add_le_add (ih (by omega)) le_rfl) _)
      · push_cast
        linarith
      · calc ((k + 1 : ℕ) : ℝ) * (s / n) ≤ n * (s / n) := mul_le_mul_of_nonneg_right hk' hd
          _ = s := mul_div_cancel₀ _ hn0.ne'
          _ ≤ s₁ := hs.2
      · have e : ((k + 1 : ℕ) : ℝ) * (s / n) - k * (s / n) = s / n := by
          push_cast
          ring
        rw [e, div_mul_eq_mul_div, div_le_one hn0]
        linarith [mul_le_mul_of_nonneg_right hs.2 hκ0]
  have h := hk n le_rfl
  rwa [mul_div_cancel₀ _ hn0.ne'] at h

/-- The norms of the free state with the kernel `J + s₁q` are finite. -/
theorem free_norm_ne_top (hgb : IsFerroParam g b) {J q : Site → ℝ} (hJ : IsInteractionKernel J) (hq : ∀ z, 0 ≤ q z) (hqe : ∀ z, q (-z) = q z)
    (hqs : Summable q) {s₁ : ℝ} (hs₁ : 0 ≤ s₁) (hfin : ∀ m, Odd m → cumulantNorm (freeState g b J 0) m ≠ ⊤)
    (hθ : cumulantNorm (freeState g b J 0) 1 * (ENNReal.ofReal s₁ * ∑' z, ENNReal.ofReal (q z)) < 1) {m : ℕ} (hm : Odd m) :
    cumulantNorm (freeState g b (fun z => J z + s₁ * q z) 0) m ≠ ⊤ := by
  obtain ⟨C, hCt, hC⟩ := exists_box_bound hgb hJ hq hqe hqs hs₁ hfin hθ m hm
  refine ((iSup_le fun a => ?_ : _ ≤ C).trans_lt hCt.lt_top).ne
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  have hlim : Tendsto (fun k : ℕ => ∑ x ∈ F, if x none = a then ENNReal.ofReal (signedCumulant (boxLaw g b (fun z => J z + s₁ * q z) (box k) 0) x) else 0) atTop
      (𝓝 (∑ x ∈ F, if x none = a then ENNReal.ofReal (signedCumulant (freeState g b (fun z => J z + s₁ * q z) 0) x) else 0)) := by
    refine tendsto_finsetSum _ fun x _ => ?_
    split_ifs
    · exact (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_box hgb (isInteractionKernel_add hJ hq hqe hqs hs₁) x)
    · exact tendsto_const_nhds
  refine le_of_tendsto' hlim fun k => (ENNReal.sum_le_tsum F).trans (le_trans ?_ (hC (box k) s₁ ⟨hs₁, le_rfl⟩))
  exact le_iSup (fun a => ∑' x : Option (Fin m) → Site, if x none = a then
    ENNReal.ofReal (signedCumulant (boxLaw g b (fun z => J z + s₁ * q z) (box k) 0) x) else 0) a

end Phi44Eps.Proofs.FlowEquations
