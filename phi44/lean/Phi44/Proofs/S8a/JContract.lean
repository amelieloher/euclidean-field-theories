module

public import Phi44.Statements.S8a.Reference
public import Phi44.Statements.Foundations.S7.ReferenceChain
public import Phi44.Statements.Foundations.S7.ReferenceCompose
public import Phi44.Statements.Foundations.Fnd.Gaussian
public import Phi44.Statements.S7.GaussianReference
import Phi44.Proofs.S8a.JContract.Profile
import Phi44.Proofs.S8a.JContract.Geometry
import Phi44.Proofs.S8a.JContract.Gaussian
import Phi44.Proofs.S8a.JContract.Transfer
import Phi44.Proofs.S8a.JContract.Quartic
import Phi44.Proofs.S7.Capacity.Weighted

/-!
# Lemma 8.9 (i) and the contraction at any rate

Paper lines 1949–1981 and 2545–2553.
-/

open Filter MeasureTheory Finset
open scoped Topology

namespace Phi44.Proofs

open JContract

private theorem eventually_small_pos {d : ℝ} (hd : 0 < d) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < ρ ∧ ρ ≤ d := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hd)] with ρ h₀ hd'
  exact ⟨h₀, le_of_lt hd'⟩

private theorem eventually_cast_ge (C : ℝ) : ∀ᶠ b : ℕ in atTop, C ≤ (b : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_ge C
  filter_upwards [eventually_ge_atTop n] with b hb
  exact hn.trans (Nat.cast_le.mpr hb)

/-- Contraction of a third derivative at arbitrary input rate, as in Lemma 8.21. -/
public theorem jContractionAnyRate_of (h1 : GaussianReference.Stmt) (_h2 : ReferenceChain.Stmt)
    (h3 : ReferenceChain.compose.Stmt) (h4 : GibbsLaw.quadratic.Stmt) : JContraction.anyRate.Stmt := by
  obtain ⟨c, hc, C, hC, hprofile⟩ := linkProfile h1 h3
  obtain ⟨U, hU, hFine⟩ := fineMass (show 0 < c / 2 by positivity)
  unfold JContraction.anyRate.Stmt
  filter_upwards [eventually_small_pos (show 0 < c / 4 by positivity)] with ρ hρ
  filter_upwards [eventually_ge_atTop (4 : ℕ), eventually_cast_ge (2 * C)] with b hb hbC
  intro _ ho r hr a ha
  have hb₀ : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
  have hb₄ : (4 : ℝ) ≤ b := by exact_mod_cast hb
  have hr₀ : 0 < r := hr.1
  let s := min r (c / (4 * b))
  let q := min (2 * r) (ρ / 2)
  let A := max (a / 2) 1
  have hA : 0 ≤ A := le_trans zero_le_one (le_max_right _ _)
  have hs : 0 ≤ s := (lt_min hr₀ (by positivity)).le
  have hsB : s * (b : ℝ) ≤ c / 4 := by
    have hh := mul_le_mul_of_nonneg_right (min_le_right r (c / (4 * b))) hb₀.le
    refine hh.trans_eq ?_
    field_simp
  have hq : q ≤ s * (b : ℝ) / 2 := by
    rcases le_total r (c / (4 * b)) with h | h
    · change q ≤ min r (c / (4 * b)) * (b : ℝ) / 2
      rw [min_eq_left h]
      exact (min_le_left _ _).trans (by nlinarith only [mul_nonneg hr₀.le (sub_nonneg.mpr hb₄)])
    · change q ≤ min r (c / (4 * b)) * (b : ℝ) / 2
      rw [min_eq_right h]
      refine (min_le_right _ _).trans ?_
      calc
        ρ / 2 ≤ c / 8 := by linarith only [hρ.2]
        _ = _ := by field_simp; norm_num
  obtain ⟨L₀, hL₀, hMass⟩ := capacity_exp_mass hr₀
  let K := (C / b) * (U * (b : ℝ)^4)
  let L := max L₀ (Real.exp (c / 2))
  let D := (2 * Real.exp (C * a ^ 2 / 2)) * (L * L + 2 * K)
  have hK : 0 < K := by dsimp [K]; positivity
  have hL : 0 < L := hL₀.trans_le (le_max_left _ _)
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨(K * Real.exp (2 * s * b)) ^ 3 * (D * Real.exp (2 * s * b)) * (b : ℝ)^4,
    by positivity, ?_⟩
  intro N _ hN m ν hν t ht _ ε hε F hF hbound z
  obtain ⟨hpd, hJ, _, hrow, hdiag⟩ := hprofile b (by omega) ho N hN m ν t hν ht
  obtain ⟨hd, hG, hμ⟩ := referenceLaw h4 b m N ν t hpd z
  let J := refJ b m N ν t
  have hcol (x : TorusSite (b * N)) (y : TorusSite N) :
      ∑ u, decay r x u * |J u y| ≤ K * decay s x (scaleSite b y) := by
    apply entrySum J hs hJ _ (by positivity)
    intro x y
    have hrs : 0 ≤ r - s := sub_nonneg.mpr (min_le_left ..)
    have hcs : c / 2 / (b : ℝ) ≤ c / (b : ℝ) - s := by
      have h := (le_div_iff₀ hb₀).mpr hsB
      linarith only [h, div_nonneg hc.le hb₀.le,
        show c / 4 / (b : ℝ) = (c / b) / 4 by ring,
        show c / 2 / (b : ℝ) = (c / b) / 2 by ring]
    calc
      _ ≤ ∑ u : TorusSite (b * N), decay (c / 2 / (b : ℝ)) u (scaleSite b y) := by
        apply sum_le_sum
        intro u _
        have hh : decay (r - s) x u ≤ 1 :=
          (decay_mono hrs x u).trans_eq (by simp [decay])
        exact (mul_le_mul hh (decay_mono hcs u (scaleSite b y)) (decay_pos ..).le zero_le_one).trans_eq
          (one_mul _)
      _ ≤ _ := hFine b N y
  have hrow' (x : TorusSite (b * N)) : ∑ y, 2 * |J x y| ≤ 1 := by
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (hrow x) (by norm_num)).trans ?_
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hb₀).mpr (by simpa only [one_mul] using hbC)
  have hmass (x : TorusSite (b * N)) : ∑ u, decay r x u ≤ L :=
    (hMass (b * N) x).trans (le_max_left _ _)
  have hone (x : TorusSite (b * N)) : 1 ≤ L * ∑ y : TorusSite N,
      decay s x (scaleSite b y) * Real.exp (A * |z y|) :=
    (centerOne x z hs (by linarith only [hsB]) hA).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sum_nonneg fun _ _ =>
        (mul_pos (decay_pos ..) (Real.exp_pos _)).le))
  obtain ⟨hi, hW⟩ := momentLeg J _ z _ hμ hG (ha.trans' zero_le_one) (le_max_left _ _)
    hdiag hrow' hL.le hmass hcol hone
  refine ⟨hd, fun ys => ?_⟩
  exact growingBound J _ z hε hA hs hq hK.le hD.le hcol hi hW F hF hbound ys

private theorem scalePower {b B : ℝ} (hb : b ≠ 0) (k : ℕ) :
    (B / b)^k * b^4 = B^k * b^((4 : ℤ) - k) := by
  rw [zpow_sub₀ hb, zpow_natCast, show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl, zpow_natCast, div_pow]
  ring

private theorem envPositive {N k : ℕ} [NeZero N] (q : ℝ) (ys : Fin k → TorusSite N) :
    0 < env q 1 ys := by
  unfold env
  exact sum_pos (fun _ _ => by simp only [Pi.one_apply, one_mul]; exact Real.exp_pos _) univ_nonempty

/-- Lemma 8.9 (i), including the improved quartic estimates at zero total. -/
public theorem jContractionPartI_of (h1 : GaussianReference.Stmt) (_h2 : ReferenceChain.Stmt)
    (h3 : ReferenceChain.compose.Stmt) (h4 : GibbsLaw.quadratic.Stmt) : JContraction.partI.Stmt := by
  obtain ⟨c, hc, C, hC, hprofile⟩ := linkProfile h1 h3
  obtain ⟨U, hU, hCoarse⟩ := coarseMass (show 0 < c / 2 by positivity)
  obtain ⟨V, hV, hFine⟩ := fineMass (show 0 < c / 2 by positivity)
  unfold JContraction.partI.Stmt
  filter_upwards [eventually_small_pos (show 0 < c / 4 by positivity)] with ρ hρ
  intro r hr
  have hr₀ : 0 < r := hr.1
  obtain ⟨L₀, hL₀, hMass⟩ := capacity_exp_mass (show 0 < r / 2 by positivity)
  let L := max L₀ (Real.exp (2 * c))
  let K₀ := C * L₀
  let E := Real.exp (2 * c)
  let B := K₀ * E
  let D := (2 * Real.exp (C * 1 ^ 2 / 2)) * (L * L + 2 * K₀)
  let Aₙ := 12 * C ^ 4 * (ρ / 8)⁻¹ * U ^ 3 * V
  let Aₚ := 12 * C ^ 4 * (r / 4)⁻¹ * L₀ ^ 4 * E ^ 4
  have hL : 0 < L := hL₀.trans_le (le_max_left _ _)
  have hK₀ : 0 < K₀ := mul_pos hC hL₀
  have hE : 0 < E := Real.exp_pos _
  have hB : 0 < B := mul_pos hK₀ hE
  have hD : 0 < D := by dsimp only [D]; positivity
  have hρ₀ : 0 < ρ := hρ.1
  have hAₙ : 0 < Aₙ := by dsimp only [Aₙ]; positivity
  have hAₚ : 0 < Aₚ := by dsimp only [Aₚ]; positivity
  let Ck (k : ℕ) := B ^ k + B ^ k * (D * E) + Aₙ + Aₚ
  have hCk (k : ℕ) : 0 < Ck k := by dsimp only [Ck]; positivity
  refine ⟨Ck, hCk, ?_⟩
  filter_upwards [eventually_ge_atTop (3 : ℕ), eventually_cast_ge (2 * C),
      eventually_cast_ge (64 * c / r), eventually_cast_ge (64 * c / ρ)] with b hb hbC hbr hbρ
  intro _ ho N _ hN m ν hν t ht _
  have hb₀ : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  let s := c / (b : ℝ)
  let K := K₀ / (b : ℝ)
  let q := 2 * ρ
  have hs : 0 ≤ s := div_nonneg hc.le hb₀.le
  have hq : q ≤ c / 2 := by dsimp only [q]; linarith only [hρ.2]
  have hsb : s * (b : ℝ) = c := div_mul_cancel₀ _ hb₀.ne'
  have hEs : Real.exp (2 * s * b) = E := by rw [mul_assoc, hsb]
  have hq' : q ≤ s * (b : ℝ) / 2 := by rwa [hsb]
  have hrs : 8 * s ≤ r / 4 := by
    have hh := (div_le_iff₀ hr₀).mp hbr
    have hd : (64 * c) / (b : ℝ) ≤ r := (div_le_iff₀ hb₀).mpr (by linarith only [hh])
    dsimp only [s]
    linarith only [hd, show 64 * c / (b : ℝ) = 64 * (c / b) by ring, hr₀]
  have hρs : 8 * s ≤ ρ / 8 := by
    have hh := (div_le_iff₀ hρ.1).mp hbρ
    have hd : (64 * c) / (b : ℝ) ≤ ρ := (div_le_iff₀ hb₀).mpr (by linarith only [hh])
    dsimp only [s]
    linarith only [hd, show 64 * c / (b : ℝ) = 64 * (c / b) by ring]
  have hK : 0 ≤ K := div_nonneg hK₀.le hb₀.le
  have hKle : K ≤ K₀ := div_le_self hK₀.le hb₁
  obtain ⟨hpd, hJ, hgrad, hrow, hdiag⟩ := hprofile b hb ho N hN m ν t hν ht
  let J := refJ b m N ν t
  have hgrad' (x y k) : |J (x + unitSite k) y - J x y| ≤
      ((C / b) / b) * decay s x (scaleSite b y) := by
    simpa only [J, decay, s, div_div, ← pow_two] using hgrad x y k
  have hmass₀ (x : TorusSite (b * N)) : ∑ u, decay (r / 2) x u ≤ L₀ := hMass (b * N) x
  have hcol (x : TorusSite (b * N)) (y : TorusSite N) :
      ∑ u, decay r x u * |J u y| ≤ K * decay s x (scaleSite b y) := by
    rw [show K = (C / b) * L₀ by dsimp only [K, K₀]; ring]
    apply entrySum J hs hJ _ (by positivity)
    intro x y
    change (∑ u, decay (r - s) x u * decay (s - s) u (scaleSite b y)) ≤ L₀
    have hz (u : TorusSite (b * N)) : decay (s - s) u (scaleSite b y) = 1 := by simp [decay]
    simp only [hz, mul_one]
    have hrate : r / 2 ≤ r - s := by linarith only [hrs, hr₀]
    exact (sum_le_sum fun u _ => decay_mono hrate x u).trans (hmass₀ x)
  have hrow' (x : TorusSite (b * N)) : ∑ y, 2 * |J x y| ≤ 1 := by
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (hrow x) (by norm_num)).trans ?_
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hb₀).mpr (by simpa only [one_mul] using hbC)
  have hmass (x : TorusSite (b * N)) : ∑ u, decay r x u ≤ L :=
    (sum_le_sum fun u _ => decay_mono (by linarith only [hr₀]) x u).trans
      ((hmass₀ x).trans (le_max_left _ _))
  have hcoeff (k : ℕ) : (K * E)^k * (b : ℝ)^4 = B ^ k * (b : ℝ)^((4 : ℤ) - k) := by
    rw [show K * E = B / b by dsimp only [K, B]; ring, scalePower hb₀.ne']
  refine ⟨fun z => (referenceLaw h4 b m N ν t hpd z).1, ?_, ?_⟩
  · intro k _ ε hε
    constructor
    · intro F hF hbound z ys
      obtain ⟨_, hG, hμ⟩ := referenceLaw h4 b m N ν t hpd z
      have hone (x : TorusSite (b * N)) : 1 ≤ L * ∑ y : TorusSite N,
          decay s x (scaleSite b y) * Real.exp (1 * |z y|) :=
        (centerOne x z hs (by rw [mul_assoc, hsb]) zero_le_one).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (sum_nonneg fun _ _ =>
            (mul_pos (decay_pos ..) (Real.exp_pos _)).le))
      obtain ⟨hi, hW⟩ := momentLeg J _ z _ hμ hG zero_le_one (by norm_num : (1 : ℝ) / 2 ≤ 1)
        hdiag hrow' hL.le hmass hcol hone
      have hW' (x : TorusSite (b * N)) :
          (∑ u, decay r x u * ∫ φ, Real.exp |((1 : ℝ) • φ) u| ∂conditionalLaw b (refQuad b m (b * N) ν t) z) ≤
            D * ∑ y, decay s x (scaleSite b y) * Real.exp (1 * |z y|) := by
        refine (hW x).trans (mul_le_mul_of_nonneg_right ?_
          (sum_nonneg fun _ _ => (mul_pos (decay_pos ..) (Real.exp_pos _)).le))
        dsimp only [D]
        gcongr
      have hbound' (φ) (xs) : |F φ xs| ≤ ε * envGrowth r 1 xs ((1 : ℝ) • φ) := by
        simpa only [one_smul] using hbound φ xs
      obtain ⟨hI, hEint⟩ := growingBound J _ z hε zero_le_one hs hq' hK hD.le hcol hi hW' F hF hbound' ys
      refine ⟨hI, hEint.trans ?_⟩
      simp only [one_smul, hEs]
      have h := mul_le_mul_of_nonneg_right (show B ^ k * (D * E) ≤ Ck k by
        dsimp only [Ck]; linarith only [pow_nonneg hB.le k, hAₙ.le, hAₚ.le])
        (zpow_nonneg hb₀.le (4 - (k : ℤ)))
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hε)
        (show 0 ≤ envGrowth q 1 ys z from sum_nonneg fun _ _ => by
          simp only [Pi.one_apply, one_mul]
          positivity)
      refine le_trans ?_ hh
      linear_combination (D * E * ε * envGrowth q 1 ys z) * hcoeff k
    · intro F hbound ys
      have hh := blockEnvelopePlain ys hs hq' (fun x i => ∑ u, decay r x u * |J u (ys i)|)
        (fun _ _ => sum_nonneg fun _ _ => mul_nonneg (decay_pos ..).le (abs_nonneg _))
        (fun x i => hcol x (ys i)) hK
      rw [hEs, hcoeff] at hh
      refine (contractEnvelope J r ε F hbound ys).trans ((mul_le_mul_of_nonneg_left hh hε).trans ?_)
      have h := mul_le_mul_of_nonneg_right (show B ^ k ≤ Ck k by
        dsimp only [Ck]; linarith only [mul_nonneg (pow_nonneg hB.le k) (mul_nonneg hD.le hE.le), hAₙ.le, hAₚ.le])
        (zpow_nonneg hb₀.le (4 - (k : ℤ)))
      exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hε)
        (envPositive q ys).le)
  · intro F hF hzero
    constructor
    · have h := quarticNorm J hc hC.le hρ.1 (by linarith only [hρ.2, hc]) hρs hU.le
        (hCoarse b N) (hFine b N) hJ hgrad' F hF hzero
      refine h.trans ?_
      apply mul_le_mul_of_nonneg_right _ (norm4Nonneg ρ F)
      apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hb₀.le)
      change Aₙ ≤ Ck 4
      dsimp only [Ck]
      linarith only [pow_nonneg hB.le 4, mul_nonneg (pow_nonneg hB.le 4) (mul_nonneg hD.le hE.le), hAₚ.le]
    · intro ε hbound ys
      have h := quarticPointwise J hc hC.le hr₀ hq hrs hL₀.le hmass₀ hJ hgrad' F hF hzero ε hbound ys
      have hε : 0 ≤ ε := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hbound (fun _ => 0)))
        (envPositive r (fun _ : Fin 4 => (0 : TorusSite (b * N))))
      refine h.trans ?_
      apply mul_le_mul_of_nonneg_right _ (envPositive q ys).le
      apply mul_le_mul_of_nonneg_right _ hε
      apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hb₀.le)
      change Aₚ ≤ Ck 4
      dsimp only [Ck]
      linarith only [pow_nonneg hB.le 4, mul_nonneg (pow_nonneg hB.le 4) (mul_nonneg hD.le hE.le), hAₙ.le]

end Phi44.Proofs
