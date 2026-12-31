module

public import Phi44Eps.Proofs.S7.Scaled.Weights
import Phi44Eps.Proofs.S7.Scaled.Reindex
import Phi44Eps.Proofs.S7.Running.Derivative
import Phi44Eps.Proofs.S7.Running.Sums

/-!
# Products in the insertion equation

Lines 1845–1851 of the paper. Singleton sides give the displacements of the
individual sites. The other products give the joins between higher cumulants.
-/

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.Scaled

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

section Products

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private noncomputable def productBetween (μ : Measure Field) (R : ℝ) (x : ι → Site) (B D : Finset ι)
    (p : Site × Site) : ℝ :=
  smoothingKernel R (p.1 - p.2) *
    (signedCumulant μ (attachSite (fun i : B => x i) p.1) *
      signedCumulant μ (attachSite (fun i : D => x i) p.2))

private noncomputable def productTerm (μ : Measure Field) (R : ℝ) (x : ι → Site) (B : Finset ι)
    (p : Site × Site) : ℝ := productBetween μ R x B Bᶜ p

private noncomputable def productSum (μ : Measure Field) (R : ℝ) (x : ι → Site) (B : Finset ι) : ℝ :=
  ∑' p, productTerm μ R x B p

private theorem attach_translate {κ : Type} (x : κ → Site) (a t : Site) :
    attachSite (fun i => x i + t) (a + t) = fun j => attachSite x a j + t := by
  funext j
  cases j <;> rfl

private theorem productTerm_translate (hp : IsFlowParam ε g lam) (hR : 0 < R)
    (x : ι → Site) (B : Finset ι) (p : Site × Site) (t : Site) :
    productTerm (cutLaw ε g lam R 0) R (fun i => x i + t) B (p.1 + t, p.2 + t) =
      productTerm (cutLaw ε g lam R 0) R x B p := by
  simp only [productTerm, productBetween, add_sub_add_right_eq_sub, attach_translate, cumulant_translate hp hR]

private theorem productTerm_compl (μ : Measure Field) (x : ι → Site) (B : Finset ι) (p : Site × Site) :
    productTerm μ R x Bᶜ p = productTerm μ R x B p.swap := by
  change productBetween μ R x Bᶜ (Bᶜ)ᶜ p = productBetween μ R x B Bᶜ p.swap
  rw [compl_compl]
  simp only [productBetween, Prod.fst_swap, Prod.snd_swap]
  rw [← FlowRunning.smoothingKernel_neg R (p.2 - p.1), neg_sub, mul_comm (signedCumulant μ (attachSite (fun i : (Bᶜ : Finset ι) => x i) p.1))]

private theorem productSum_compl (μ : Measure Field) (x : ι → Site) (B : Finset ι) :
    productSum μ R x Bᶜ = productSum μ R x B := by
  simp only [productSum, productTerm_compl]
  exact (Equiv.prodComm Site Site).tsum_eq _

private theorem productTerm_nonneg (hp : IsFlowParam ε g lam) (hR : 0 < R)
    (hι : Even (Fintype.card ι)) (x : ι → Site) {B : Finset ι} (hB : Odd #B) (p : Site × Site) :
    0 ≤ productTerm (cutLaw ε g lam R 0) R x B p := by
  have he (A : Finset ι) (hA : Odd #A) : Even (Fintype.card (Option A)) := by
    simpa [Fintype.card_option, Fintype.card_coe, Nat.even_add_one, Nat.not_even_iff_odd] using hA
  have hc : Odd #(Bᶜ : Finset ι) := by
    obtain ⟨k, hk⟩ := hι
    obtain ⟨j, hj⟩ := hB
    have hle := card_le_univ B
    rw [card_compl, hk, hj]
    exact ⟨k - j - 1, by omega⟩
  exact mul_nonneg (FlowRunning.smoothingKernel_nonneg R _) (mul_nonneg
    (FlowRunning.cumulant_nonneg hp hR _ (he B hB) (by simp) _)
    (FlowRunning.cumulant_nonneg hp hR _ (he Bᶜ hc) (by simp) _))

private theorem sum_productTerm (μ : Measure Field) (x : ι → Site) (p : Site × Site) :
    ∑ B : Finset ι with Odd #B, productTerm μ R x B p =
      smoothingKernel R (p.1 - p.2) * insertionPairs μ x p.1 p.2 := by
  rw [insertionPairs, mul_sum]
  rfl

private theorem productSum_singleton (hp : IsFlowParam ε g lam) (hR : 0 < R)
    (hC : 0 < cutChi ε g lam R) {n : ℕ} (hι : Fintype.card ι = 2 * n) (x : ι → Site) (i : ι)
    (hs : Summable (productTerm (cutLaw ε g lam R 0) R x {i})) :
    prefactor ε g lam n R * productSum (cutLaw ε g lam R 0) R x {i} =
      cutChi ε g lam R * jumpShape (jumpWeight ε g lam R) i (shapeWeight ε g lam R) x := by
  let G := twoPoint (cutLaw ε g lam R 0)
  let V : (ι → Site) → ℝ := signedCumulant (cutLaw ε g lam R 0)
  let C := cutChi ε g lam R
  let A := prefactor ε g lam n R
  let f := productTerm (cutLaw ε g lam R 0) R x ({i} : Finset ι)
  have heq (a b : Site) : f (a, b) =
      smoothingKernel R (a - b) * (G (x i - a) * V (Function.update x i b)) := by
    simp only [f, productTerm, productBetween, cumulant_attach_singleton hp hR, cumulant_attach_compl_singleton, G, V]
  have hconv (b : Site) :
      ∑' a : Site, smoothingKernel R (a - b) * G (x i - a) =
        C * jumpWeight ε g lam R (x i - b) := by
    rw [jumpWeight, siteConv, ← tsum_mul_left, ← (Equiv.subLeft (x i)).tsum_eq
      (fun a => smoothingKernel R (a - b) * G (x i - a))]
    refine tsum_congr fun z => ?_
    have harg : x i - z - b = x i - b - z := by abel
    change smoothingKernel R (x i - z - b) * G (x i - (x i - z)) =
      C * (G z / C * smoothingKernel R (x i - b - z))
    rw [sub_sub_cancel, harg, ← mul_assoc, mul_div_cancel₀ _ hC.ne', mul_comm]
  have hswap : Summable (fun p : Site × Site => f p.swap) :=
    (Equiv.prodComm Site Site).summable_iff.2 hs
  calc
    _ = A * ∑' p : Site × Site, f p.swap := congrArg (A * ·) ((Equiv.prodComm Site Site).tsum_eq f).symm
    _ = A * ∑' b : Site, (C * jumpWeight ε g lam R (x i - b)) * V (Function.update x i b) := by
      rw [hswap.tsum_prod]
      refine congrArg (A * ·) (tsum_congr fun b => ?_)
      simp only [Prod.swap_prod_mk, heq, ← mul_assoc, tsum_mul_right, hconv]
    _ = _ := by
      rw [jumpShape, ← tsum_mul_left, ← tsum_mul_left]
      exact tsum_congr fun b => by rw [weight_eq hι]; change _ = C * (_ * (A * _)); ring

private theorem productSum_join (hR : 0 < R) (hC : 0 < cutChi ε g lam R)
    {n r s : ℕ} (hrs : r + s = n + 1) (x : ι → Site) (B : Finset ι)
    (hr : Fintype.card (Option B) = 2 * r) (hs : Fintype.card (Option (Bᶜ : Finset ι)) = 2 * s) :
    prefactor ε g lam n R * productSum (cutLaw ε g lam R 0) R x B =
      cutChi ε g lam R * scaledChi ε g lam R * joinShape R B (shapeWeight ε g lam R) (shapeWeight ε g lam R) x := by
  rw [productSum, joinShape, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun p => ?_
  rw [weight_eq hr, weight_eq hs, productTerm, productBetween, ← join_prefactor (ε := ε) (g := g) (lam := lam) hR hC hrs]
  ring

end Products

private theorem summable_at (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤)
    {n : ℕ} (hn : 1 ≤ n) (x : Fin (2 * n) → Site) :
    (Summable fun p : Site × Site => smoothingKernel R (p.1 - p.2) * insertionPairs (cutLaw ε g lam R 0) x p.1 p.2) ∧
    Summable fun p : Site × Site => smoothingKernel R (p.1 - p.2) * signedCumulant (cutLaw ε g lam R 0)
      (attachSite (attachSite x p.1) p.2) := by
  let i₀ : Fin (2 * n) := ⟨0, by omega⟩
  let z : PinnedFamily Site (2 * n) := ⟨fun i => x i - x i₀, fun i hi => by
    exact sub_eq_zero.mpr (congrArg x (Fin.ext hi))⟩
  let E := (Equiv.addRight (-(x i₀))).prodCongr (Equiv.addRight (-(x i₀)))
  have hx : (fun i => z.1 i + x i₀) = x := funext fun _ => sub_add_cancel _ _
  obtain ⟨-, hJ, hT⟩ := FlowRunning.summable_sums hp hR hχ hn
  constructor
  · refine (E.summable_iff.2 (hJ.prod_factor z)).congr ?_
    rintro ⟨a, b⟩
    change smoothingKernel R ((a + -x i₀) - (b + -x i₀)) *
      insertionPairs (cutLaw ε g lam R 0) z.1 (a + -x i₀) (b + -x i₀) = _
    rw [← sum_productTerm (p := (a + -x i₀, b + -x i₀)), ← sum_productTerm (p := (a, b))]
    refine sum_congr rfl fun B _ => ?_
    have h := productTerm_translate hp hR z.1 B (a + -x i₀, b + -x i₀) (x i₀)
    rw [hx] at h
    simpa only [neg_add_cancel_right] using h.symm
  · refine (E.summable_iff.2 (hT.prod_factor z)).congr ?_
    rintro ⟨a, b⟩
    let μ := cutLaw ε g lam R 0
    let u := attachSite (attachSite z.1 (a + -x i₀)) (b + -x i₀)
    change smoothingKernel R ((a + -x i₀) - (b + -x i₀)) * signedCumulant μ u =
      smoothingKernel R (a - b) * signedCumulant μ (attachSite (attachSite x a) b)
    rw [add_sub_add_right_eq_sub]
    refine congrArg (smoothingKernel R (a - b) * ·) ?_
    have h := cumulant_translate hp hR u (x i₀)
    have hu : (fun i => u i + x i₀) = attachSite (attachSite x a) b := by
      change (fun i => attachSite (attachSite z.1 (a + -x i₀)) (b + -x i₀) i + x i₀) = _
      rw [← attach_translate, ← attach_translate, hx, neg_add_cancel_right, neg_add_cancel_right]
    rw [hu] at h
    exact h.symm

private theorem sum_partition {n : ℕ} (hn : 2 ≤ n) (f : Finset (Fin (2 * n)) → ℝ)
    (hf : ∀ B, f Bᶜ = f B) :
    ∑ B : Finset (Fin (2 * n)) with Odd #B, f B =
      2 * (∑ i, f {i}) +
        ∑ B : Finset (Fin (2 * n)) with Odd #B ∧ 3 ≤ #B ∧ #B ≤ 2 * n - 3, f B := by
  let s : Finset (Finset (Fin (2 * n))) := univ.filter (fun B => Odd #B)
  have h₁ : ∑ B ∈ s.filter (fun B => #B = 1), f B = ∑ i, f {i} := by
    symm
    apply sum_bij (fun i _ => {i})
    · intro i _
      simp [s]
    · intro i _ j _ h
      simpa only [singleton_inj] using h
    · intro B hB
      obtain ⟨i, rfl⟩ := card_eq_one.1 (mem_filter.1 hB).2
      exact ⟨i, mem_univ _, rfl⟩
    · intros
      rfl
  have hcard (B : Finset (Fin (2 * n))) : #Bᶜ = 2 * n - #B := by simp [card_compl]
  have hle (B : Finset (Fin (2 * n))) : #B ≤ 2 * n := by simpa using card_le_univ B
  have h₂ : ∑ B ∈ (s.filter fun B => #B ≠ 1).filter (fun B => #B = 2 * n - 1), f B =
      ∑ B ∈ s.filter (fun B => #B = 1), f B := by
    symm
    apply sum_bij (fun B _ => Bᶜ)
    · intro B hB
      have h := (mem_filter.1 hB).2
      have hc : #Bᶜ = 2 * n - 1 := (hcard B).trans (by rw [h])
      have ho : Odd #(Bᶜ : Finset (Fin (2 * n))) := ⟨n - 1, by omega⟩
      simp only [s, mem_filter, mem_univ, true_and, hc]
      exact ⟨⟨by rwa [← hc], by omega⟩, trivial⟩
    · intro A _ B _ h
      simpa only [compl_compl] using congrArg (fun C : Finset (Fin (2 * n)) => Cᶜ) h
    · intro B hB
      have h := (mem_filter.1 hB).2
      have hc : #Bᶜ = 1 := by rw [hcard, h]; omega
      exact ⟨Bᶜ, by simp [s, hc], compl_compl _⟩
    · intro B _
      exact (hf B).symm
  have hm : (s.filter fun B => #B ≠ 1).filter (fun B => #B ≠ 2 * n - 1) =
      univ.filter (fun B : Finset (Fin (2 * n)) => Odd #B ∧ 3 ≤ #B ∧ #B ≤ 2 * n - 3) := by
    ext B
    simp only [s, mem_filter, mem_univ, true_and]
    by_cases h : Odd #B
    · have hodd := h
      obtain ⟨k, hk⟩ := hodd
      have hb := hle B
      simp only [h, true_and]
      omega
    · simp [h]
  change ∑ B ∈ s, f B = _
  rw [← sum_filter_add_sum_filter_not s (fun B => #B = 1),
    ← sum_filter_add_sum_filter_not (s.filter fun B => #B ≠ 1) (fun B => #B = 2 * n - 1),
    h₂, hm, h₁]
  ring

/-- After normalization, the only products besides the middle joins are the single-site jumps. -/
public theorem prefactor_insertion (hp : IsFlowParam ε g lam) (hR : 0 < R)
    (hχ : cutSusceptibility ε g lam R < ⊤) (hC : 0 < cutChi ε g lam R) {n : ℕ} (hn : 2 ≤ n)
    (x : Fin (2 * n) → Site) :
    prefactor ε g lam n R * insertionDeriv (fun a b => flowKernel ε R (a - b)) (cutLaw ε g lam R 0) x =
      alphaExp ε * runningMass ε g lam R * (∑ i, jumpShape (jumpWeight ε g lam R) i (shapeWeight ε g lam R) x) +
        alphaExp ε * runningMass ε g lam R * scaledChi ε g lam R / 2 *
          ((∑ B : Finset (Fin (2 * n)) with Odd #B ∧ 3 ≤ #B ∧ #B ≤ 2 * n - 3,
            joinShape R B (shapeWeight ε g lam R) (shapeWeight ε g lam R) x) -
            contactShape R (shapeWeight ε g lam R) x) := by
  let μ := cutLaw ε g lam R 0
  let C := cutChi ε g lam R
  let A := prefactor ε g lam n R
  let K := smoothingKernel R
  let T (p : Site × Site) := K (p.1 - p.2) * signedCumulant μ (attachSite (attachSite x p.1) p.2)
  let P (p : Site × Site) := K (p.1 - p.2) * insertionPairs μ x p.1 p.2
  obtain ⟨hP, hT⟩ := summable_at hp hR hχ (by omega : 1 ≤ n) x
  have hV (B : Finset (Fin (2 * n))) (hB : Odd #B) : Summable (productTerm μ R x B) := by
    have hN (D : Finset (Fin (2 * n))) (hD : Odd #D) (p) :=
      productTerm_nonneg hp hR (by simp : Even (Fintype.card (Fin (2 * n)))) x hD p
    refine Summable.of_nonneg_of_le (hN B hB) (fun p => ?_) hP
    change _ ≤ smoothingKernel R (p.1 - p.2) * insertionPairs μ x p.1 p.2
    rw [← sum_productTerm]
    exact single_le_sum (fun D hD => hN D (mem_filter.1 hD).2 p) (mem_filter.2 ⟨mem_univ _, hB⟩)
  have hsplit : (∑' p, P p) = ∑ B : Finset (Fin (2 * n)) with Odd #B, productSum μ R x B := by
    calc
      (∑' p, P p) = ∑' p, ∑ B : Finset (Fin (2 * n)) with Odd #B, productTerm μ R x B p :=
        tsum_congr fun p => (sum_productTerm μ x p).symm
      _ = _ := Summable.tsum_finsetSum (fun B hB => hV B (mem_filter.1 hB).2)
  have hins : insertionDeriv (fun a b => flowKernel ε R (a - b)) μ x =
      (alphaExp ε * cutMass ε R / 2) * ((∑' p, P p) - ∑' p, T p) := by
    rw [insertionDeriv, ← (show Summable P from hP).tsum_sub (show Summable T from hT),
      ← tsum_mul_left]
    rw [← tsum_mul_left]
    exact tsum_congr fun p => by simp only [flowKernel, K, P, T]; ring
  have hjump : A * (∑ i, productSum μ R x {i}) =
      C * ∑ i, jumpShape (jumpWeight ε g lam R) i (shapeWeight ε g lam R) x := by
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun i _ => productSum_singleton hp hR hC (Fintype.card_fin _) x i (hV {i} (by simp))
  have hjoin : A * (∑ B : Finset (Fin (2 * n)) with Odd #B ∧ 3 ≤ #B ∧ #B ≤ 2 * n - 3, productSum μ R x B) =
      (C * scaledChi ε g lam R) *
        ∑ B : Finset (Fin (2 * n)) with Odd #B ∧ 3 ≤ #B ∧ #B ≤ 2 * n - 3,
          joinShape R B (shapeWeight ε g lam R) (shapeWeight ε g lam R) x := by
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun B hB => ?_
    obtain ⟨k, hk⟩ := (mem_filter.1 hB).2.1
    have hr : Fintype.card (Option B) = 2 * (k + 1) := by simp [hk]; omega
    have hs : Fintype.card (Option (Bᶜ : Finset (Fin (2 * n)))) = 2 * (n - k) := by
      have hle := card_le_univ B
      simp only [Fintype.card_fin] at hle
      simp only [Fintype.card_option, Fintype.card_coe, card_compl, Fintype.card_fin]
      omega
    have hrs : k + 1 + (n - k) = n + 1 := by
      have hkB := (mem_filter.1 hB).2.2.2
      omega
    exact productSum_join hR hC hrs x B hr hs
  have hcontact : A * (∑' p, T p) =
      C * scaledChi ε g lam R * contactShape R (shapeWeight ε g lam R) x := by
    rw [contact_eq (Fintype.card_fin (2 * n))]
    have h := contact_prefactor (ε := ε) (g := g) (lam := lam) hR hC n
    change _ * _ * C = A at h
    rw [← h]
    show _ * (∑' p, T p) = _ * (_ * ∑' p, T p)
    ring
  rw [hins, hsplit, sum_partition hn (productSum μ R x) (productSum_compl μ x)]
  change A * _ = _
  rw [show runningMass ε g lam R = cutMass ε R * C from rfl]
  linear_combination (alphaExp ε * cutMass ε R) * hjump +
    (alphaExp ε * cutMass ε R / 2) * hjoin - (alphaExp ε * cutMass ε R / 2) * hcontact

end Phi44Eps.Proofs.Scaled
