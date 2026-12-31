module

public import Phi44Eps.Statements.S5.CriticalStatements
import Phi44Eps.Proofs.Foundations.Pressure.Cubes
import Phi44Eps.Proofs.S5.FreeLaws.Increase
import Phi44Eps.Proofs.S5.FreeState.Main
import Phi44Eps.Proofs.S5.Infrared.BoxSum
import Phi44Eps.Proofs.S5.Infrared.Subcritical
import Phi44Eps.Proofs.S5.Infrared.Threshold
import Phi44Eps.Proofs.S5.Interaction.Monotone
import Phi44Eps.Proofs.S5.KernelBounds.Kinetic
import Phi44Eps.Proofs.S5.Limits.Monotone
import Phi44Eps.Proofs.S5.Limits.Rows
import Phi44Eps.Proofs.S5.Sources.Decay

/-!
# Lemma 5.9(ii): the infrared bound on `ℤ³`

Paper `paper/phi44eps.tex`, lines 1078–1103. For `χ(λ) < ∞` the first bound is `pairForm_le_of_lt_top`; it passes to the limit `λ' ↓ λ` by Lemma 5.8(i). For the second bound take for `f` the indicator of the box
`[-2n,2n]³` with `n = ⌊r⌋` (the paper has the ball of radius `2r`): `(2n+1)³ ∑_{[-n,n]³} G ≤ E[⟨f,φ⟩²] ≤ (4n+1)³ ∑_{[-4n,4n]³} A⁻¹ ≤ C n^{3+α}`.

* `infraredBoundLattice`: the target.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace Infrared

variable {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ}

/-- The first bound, if `χ(λ') < ∞` for all `λ' > λ`. -/
private theorem pairForm_le (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam))
    (H : ∀ lam' > lam, IsFerroParam g (-lam') → susceptibility ε g lam' 0 < ⊤) (s : Finset Site) (f : Site → ℝ) :
    ∑ x ∈ s, ∑ y ∈ s, f x * pairMoment (cutLawTop ε g lam ⊤ 0) x y * f y ≤ ∑ x ∈ s, ∑ y ∈ s, f x * greenKernel ε (x - y) * f y := by
  have hq : Tendsto (fun lam' : ℝ => ((⊤ : ℝ≥0∞), lam')) (𝓝[>] lam) (𝓝[≤] ⊤ ×ˢ 𝓝[≥] lam) :=
    (tendsto_const_nhdsWithin (Set.mem_Iic.2 le_rfl)).prodMk (tendsto_id.mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self))
  have hpar : ∀ᶠ lam' in 𝓝[>] lam, IsFerroParam g (-lam') := by
    by_cases ht : g = ⊤
    · have h0 : lam < 0 := neg_pos.1 (hgb.2 ht)
      exact (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds h0)).mono fun lam' h => ⟨hgb.1, fun _ => neg_pos.2 h⟩
    · exact .of_forall fun lam' => ⟨hgb.1, fun h => absurd h ht⟩
  have hG (x y : Site) : Tendsto (fun lam' : ℝ => pairMoment (cutLawTop ε g lam' ⊤ 0) x y) (𝓝[>] lam) (𝓝 (pairMoment (cutLawTop ε g lam ⊤ 0) x y)) := by
    have h := (((freeLawLimitsMonotone ε hε g lam ⊤ hgb ENNReal.zero_lt_top).2.1 2 ![x, y]).2).comp hq
    simp only [Function.comp_def, spinMoment_pair] at h
    exact h
  refine le_of_tendsto (tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ => ((hG x y).const_mul (f x)).mul_const (f y)) ?_
  filter_upwards [hpar, self_mem_nhdsWithin] with lam' h1 h2
  exact pairForm_le_of_lt_top hε h1 (H lam' h2 h1) s f

/-! ### Sums over boxes -/

private theorem sum_box_sub_le {G : Site → ℝ} (hG : ∀ x, 0 ≤ G x) {m : ℕ} {x : Site} (hx : x ∈ box m) :
    ∑ y ∈ box m, G (x - y) ≤ ∑ z ∈ box (2 * m), G z := by
  classical
  rw [← sum_image (f := G) (g := fun y => x - y) fun y _ y' _ h => sub_right_injective h]
  refine sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun z _ _ => hG z
  obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
  rw [mem_box_iff] at hx hy ⊢
  intro k
  have h1 := abs_sub (x k) (y k)
  have h2 := hx k
  have h3 := hy k
  rw [Pi.sub_apply]
  push_cast
  linarith

private theorem sum_box_le_sub {G : Site → ℝ} (hG : ∀ x, 0 ≤ G x) {n : ℕ} {x : Site} (hx : x ∈ box n) :
    ∑ z ∈ box n, G z ≤ ∑ y ∈ box (2 * n), G (y - x) := by
  classical
  have h : ∑ z ∈ box n, G z = ∑ y ∈ (box n).image fun z => z + x, G (y - x) := by
    rw [sum_image fun z _ z' _ h => add_left_injective x h]
    simp only [add_sub_cancel_right]
  rw [h]
  refine sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun y _ _ => hG _
  obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
  rw [mem_box_iff] at hx hz ⊢
  intro k
  have h1 := abs_add_le (z k) (x k)
  have h2 := hx k
  have h3 := hz k
  rw [Pi.add_apply]
  push_cast
  linarith

private theorem greenKernel_nonneg (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (x : Site) : 0 ≤ greenKernel ε x := by
  obtain ⟨c, hc, C, H⟩ := kineticKernelBounds
  obtain ⟨h1, -, -, h2, -⟩ := H ε hε
  by_cases hx : x = 0
  · rw [hx]
    exact hc.le.trans h2
  · exact (mul_nonneg hc.le (Real.rpow_nonneg (norm_nonneg _) _)).trans (h1 x hx).2.2.1

/-- The second bound for the law without cutoff, on boxes. -/
private theorem exists_sum_box_twoPoint_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ (g : ℝ≥0∞) (lam : ℝ), IsFerroParam g (-lam) →
    (∀ lam' > lam, IsFerroParam g (-lam') → susceptibility ε g lam' 0 < ⊤) → ∀ n : ℕ, 1 ≤ n →
      ∑ x ∈ box n, twoPoint (cutLawTop ε g lam ⊤ 0) x ≤ C * (n : ℝ) ^ alphaExp ε := by
  obtain ⟨K, hK, HK⟩ := exists_sum_box_greenKernel_le
  refine ⟨128 * K, by positivity, fun ε hε g lam hgb H n hn => ?_⟩
  have hJ := Limits.isInteractionKernel_cutInteraction hε lam ENNReal.zero_lt_top
  set G : Site → ℝ := twoPoint (cutLawTop ε g lam ⊤ 0) with hGdef
  have hG0 (x : Site) : 0 ≤ G x := Sources.pairMoment_freeState_nonneg hgb hJ 0 x
  set S := ∑ x ∈ box n, G x with hS
  have hlow : ((2 * n + 1 : ℕ) : ℝ) ^ 3 * S ≤ ∑ x ∈ box (2 * n), ∑ y ∈ box (2 * n), G (y - x) := by
    have hsub : box n ⊆ box (2 * n) := fun x hx => by
      rw [mem_box_iff] at hx ⊢
      exact fun k => (hx k).trans (by push_cast; linarith)
    calc ((2 * n + 1 : ℕ) : ℝ) ^ 3 * S = ∑ _x ∈ box n, S := by rw [sum_const, Pressure.card_box, nsmul_eq_mul]; push_cast; ring
      _ ≤ ∑ x ∈ box n, ∑ y ∈ box (2 * n), G (y - x) := sum_le_sum fun x hx => sum_box_le_sub hG0 hx
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => sum_nonneg fun y _ => hG0 _
  have hmid : ∑ x ∈ box (2 * n), ∑ y ∈ box (2 * n), G (y - x) ≤ ∑ x ∈ box (2 * n), ∑ y ∈ box (2 * n), greenKernel ε (x - y) := by
    have h := pairForm_le hε hgb H (box (2 * n)) fun _ => 1
    simp only [one_mul, mul_one] at h
    refine (le_of_eq ?_).trans h
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => (Sources.pairMoment_freeState_eq hgb hJ x y).symm
  have hup : ∑ x ∈ box (2 * n), ∑ y ∈ box (2 * n), greenKernel ε (x - y) ≤ ((4 * n + 1 : ℕ) : ℝ) ^ 3 * (K * ((4 * n : ℕ) : ℝ) ^ alphaExp ε) := by
    calc ∑ x ∈ box (2 * n), ∑ y ∈ box (2 * n), greenKernel ε (x - y) ≤ ∑ _x ∈ box (2 * n), K * ((4 * n : ℕ) : ℝ) ^ alphaExp ε :=
          sum_le_sum fun x hx => (sum_box_sub_le (greenKernel_nonneg hε) hx).trans (by
            rw [show 2 * (2 * n) = 4 * n by ring]
            exact HK ε hε (4 * n) (by omega))
      _ = _ := by rw [sum_const, Pressure.card_box, nsmul_eq_mul]; push_cast; ring
  have hα : alphaExp ε ≤ 2 := by unfold alphaExp; linarith [hε.2]
  have hpow : ((4 * n : ℕ) : ℝ) ^ alphaExp ε ≤ 16 * (n : ℝ) ^ alphaExp ε := by
    rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    have h4 : ((4 : ℕ) : ℝ) ^ alphaExp ε ≤ 16 := by
      refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) hα).trans (le_of_eq ?_)
      norm_num
    gcongr
  have hvol : ((4 * n + 1 : ℕ) : ℝ) ^ 3 ≤ 8 * ((2 * n + 1 : ℕ) : ℝ) ^ 3 := by
    have h : ((4 * n + 1 : ℕ) : ℝ) ≤ 2 * ((2 * n + 1 : ℕ) : ℝ) := by push_cast; linarith
    calc ((4 * n + 1 : ℕ) : ℝ) ^ 3 ≤ (2 * ((2 * n + 1 : ℕ) : ℝ)) ^ 3 := by gcongr
      _ = _ := by ring
  have hpos : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) ^ 3 := by positivity
  refine le_of_mul_le_mul_left (hlow.trans (hmid.trans (hup.trans ?_))) hpos
  calc ((4 * n + 1 : ℕ) : ℝ) ^ 3 * (K * ((4 * n : ℕ) : ℝ) ^ alphaExp ε)
      ≤ (8 * ((2 * n + 1 : ℕ) : ℝ) ^ 3) * (K * (16 * (n : ℝ) ^ alphaExp ε)) := by gcongr
    _ = _ := by ring

/-- `G_R ≤ G_∞` (line 1100). -/
private theorem twoPoint_le_top (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) {R : ℝ≥0∞} (hR : 0 < R) (x : Site) :
    twoPoint (cutLawTop ε g lam R 0) x ≤ twoPoint (cutLawTop ε g lam ⊤ 0) x := by
  rcases eq_or_ne R ⊤ with rfl | ht
  · exact le_rfl
  · have h := ((freeLawsIncrease g (-lam) (-lam) (cutInteraction ε lam R) (cutInteraction ε lam ⊤) hgb (Limits.isInteractionKernel_cutInteraction hε lam hR)
      (Limits.isInteractionKernel_cutInteraction hε lam ENNReal.zero_lt_top) le_rfl
      fun z => ((interactionIncreases ε hε lam).2.1 R ⊤ hR (lt_top_iff_ne_top.2 ht) z).le).1 2 ![0, x]).2.2
    rw [spinMoment_pair, spinMoment_pair] at h
    exact h

end Infrared

/-- **Lemma 5.9(ii)** (`l.ferro.ir`, line 1078). -/
theorem infraredBoundLattice : Phi44Eps.InfraredBound.partLattice.Stmt := by
  obtain ⟨C, hC, HC⟩ := Infrared.exists_sum_box_twoPoint_le
  refine ⟨C, fun ε hε g lam hgb hlam => ?_⟩
  have H : ∀ lam' > lam, IsFerroParam g (-lam') → susceptibility ε g lam' 0 < ⊤ :=
    hlam.elim (fun h lam' h1 h2 => Infrared.susceptibility_lt_top_of_criticalMass_lt hε h2 (h.trans_lt h1)) id
  have hJ := Limits.isInteractionKernel_cutInteraction hε lam ENNReal.zero_lt_top
  have hlim := freeStateLimit g (-lam) _ hgb hJ
  refine ⟨?_, fun s f => ?_, fun R r hR hr => ⟨(freeLawLimitsMonotone ε hε g lam R hgb hR).1, ?_⟩⟩
  · have h := hlim.1
    simp only [cutInteraction, cutKernelTop, ite_true] at h
    exact h
  · rw [← cutLawTop_top]
    exact (Infrared.integral_linear_sq hlim.2.1 s f fun x => x).trans_le (Infrared.pairForm_le hε hgb H s f)
  · have hr0 : 0 ≤ r := zero_le_one.trans hr
    have hsub : {x : Site | siteNorm x ≤ r} ⊆ (box ⌊r⌋₊ : Set Site) := fun x hx => by
      rw [mem_coe, Infrared.mem_box_iff]
      intro k
      have h : |(x k : ℝ)| ≤ r := (Infrared.abs_coord_le_siteNorm x k).trans hx
      have h1 : ((x k).natAbs : ℝ) ≤ r := by rwa [Nat.cast_natAbs, Int.cast_abs]
      have h2 := Nat.le_floor h1
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h2
    calc ∑' x : {x : Site // siteNorm x ≤ r}, ENNReal.ofReal (twoPoint (cutLawTop ε g lam R 0) x.1)
        ≤ ∑' x : (box ⌊r⌋₊ : Set Site), ENNReal.ofReal (twoPoint (cutLawTop ε g lam R 0) x.1) :=
          ENNReal.tsum_mono_subtype (fun x : Site => ENNReal.ofReal (twoPoint (cutLawTop ε g lam R 0) x)) hsub
      _ = ∑ x ∈ box ⌊r⌋₊, ENNReal.ofReal (twoPoint (cutLawTop ε g lam R 0) x) :=
          Finset.tsum_subtype' (box ⌊r⌋₊) fun x : Site => ENNReal.ofReal (twoPoint (cutLawTop ε g lam R 0) x)
      _ ≤ ∑ x ∈ box ⌊r⌋₊, ENNReal.ofReal (twoPoint (cutLawTop ε g lam ⊤ 0) x) :=
          sum_le_sum fun x _ => ENNReal.ofReal_le_ofReal (Infrared.twoPoint_le_top hε hgb hR x)
      _ = ENNReal.ofReal (∑ x ∈ box ⌊r⌋₊, twoPoint (cutLawTop ε g lam ⊤ 0) x) :=
          (ENNReal.ofReal_sum_of_nonneg fun x _ => Sources.pairMoment_freeState_nonneg hgb hJ 0 x).symm
      _ ≤ ENNReal.ofReal (C * r ^ alphaExp ε) := by
          refine ENNReal.ofReal_le_ofReal ((HC ε hε g lam hgb H _ (Nat.one_le_floor_iff _ |>.2 hr)).trans ?_)
          have hα : 0 ≤ alphaExp ε := by unfold alphaExp; linarith [hε.1]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le hr0) hα) hC

end Phi44Eps.Proofs
