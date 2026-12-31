module

public import YMFlow.M456.Statements.Common
public import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.Misc.Misc11

/-!
# Theorem D: sums over plaquettes with the weights `e^{-c dist(x,p)}`, and the points and links of a cube
(13:66-68, 13:74)
-/

public section

noncomputable section

namespace YMFlow.M456.Proofs.TheoremD

open YMFlow

variable {N : ℕ} {L : ℕ+}

/-- The bound of `Σ_p e^{-κ dist(x,p)}`. -/
def plaqSum (κ : ℝ) : ℝ :=
  8 * (Fintype.card {ij : Dir × Dir // ij.1 < ij.2} * YMFlow.Lib.Graphs.B1 (κ / 4) ^ 4)

theorem sum_shift_le {κ : ℝ} (hκ : 0 < κ) (x : Pt (Torus L)) (g : Plaq (Torus L) → Pt (Torus L))
    (hg : ∀ ij, ∃ v, ∀ y, g (y, ij) = y + v) :
    ∑ p, Real.exp (-(κ * (pdist x (g p) : ℝ))) ≤
      Fintype.card {ij : Dir × Dir // ij.1 < ij.2} * YMFlow.Lib.Graphs.B1 (κ / 4) ^ 4 := by
  rw [Fintype.sum_prod_type_right]
  refine (Finset.sum_le_card_nsmul _ _ (YMFlow.Lib.Graphs.B1 (κ / 4) ^ 4) fun ij _ => ?_).trans
    (by rw [nsmul_eq_mul, Finset.card_univ])
  obtain ⟨v, hv⟩ := hg ij
  simp_rw [hv]
  exact (le_of_eq (Equiv.sum_comp (Equiv.addRight v) fun y => Real.exp (-(κ * (pdist x y : ℝ))))).trans
    (YMFlow.Lib.Graphs.sum_pdist_right_le hκ x)

theorem links_shift (k : Fin 4) (ij : {ij : Dir × Dir // ij.1 < ij.2}) :
    ∃ v : Pt (Torus L), ∀ y, (Plaq.links ((y, ij) : Plaq (Torus L)) k).1 = y + v := by
  fin_cases k
  · exact ⟨0, fun y => by simp [Plaq.links]⟩
  · exact ⟨unit ij.1.1, fun y => by simp [Plaq.links]⟩
  · exact ⟨unit ij.1.2, fun y => by simp [Plaq.links]⟩
  · exact ⟨0, fun y => by simp [Plaq.links]⟩

theorem links_dir (k : Fin 4) (ij : {ij : Dir × Dir // ij.1 < ij.2}) (y y' : Pt (Torus L)) :
    (Plaq.links ((y, ij) : Plaq (Torus L)) k).2 = (Plaq.links ((y', ij) : Plaq (Torus L)) k).2 := by
  fin_cases k <;> rfl

theorem tgt_shift (k : Fin 4) (ij : {ij : Dir × Dir // ij.1 < ij.2}) :
    ∃ v : Pt (Torus L), ∀ y, (Plaq.links ((y, ij) : Plaq (Torus L)) k).tgt = y + v := by
  obtain ⟨v, hv⟩ := links_shift (L := L) k ij
  refine ⟨v + unit (Plaq.links ((0, ij) : Plaq (Torus L)) k).2, fun y => ?_⟩
  unfold Link.tgt
  rw [hv, links_dir k ij y 0, add_assoc]

/-- `Σ_p e^{-κ dist(x,p)} ≤ C(κ)` (13:74, "the weights have a bounded sum"). -/
theorem sum_plaq_exp_le {κ : ℝ} (hκ : 0 < κ) (x : Pt (Torus L)) :
    ∑ p : Plaq (Torus L), Real.exp (-(κ * (M456.plaqVertDist x p : ℝ))) ≤ plaqSum κ := by
  have h1 : ∀ p : Plaq (Torus L), Real.exp (-(κ * (M456.plaqVertDist x p : ℝ))) ≤
      ∑ k : Fin 4, (Real.exp (-(κ * (pdist x (p.links k).1 : ℝ))) +
        Real.exp (-(κ * (pdist x (p.links k).tgt : ℝ)))) := by
    intro p
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      fun k : Fin 4 => min (pdist x (p.links k).1) (pdist x (p.links k).tgt)
    have hk' : M456.plaqVertDist x p = min (pdist x (p.links k).1) (pdist x (p.links k).tgt) := hk
    refine le_trans ?_ (Finset.single_le_sum (f := fun k : Fin 4 =>
      (Real.exp (-(κ * (pdist x (p.links k).1 : ℝ))) + Real.exp (-(κ * (pdist x (p.links k).tgt : ℝ)))))
      (fun _ _ => by positivity) (Finset.mem_univ k))
    rw [hk']
    rcases min_choice (pdist x (p.links k).1) (pdist x (p.links k).tgt) with h | h <;> rw [h]
    · exact le_add_of_nonneg_right (Real.exp_pos _).le
    · exact le_add_of_nonneg_left (Real.exp_pos _).le
  refine (Finset.sum_le_sum fun p _ => h1 p).trans ?_
  rw [Finset.sum_comm]
  have h2 : ∀ k : Fin 4, ∑ p : Plaq (Torus L), (Real.exp (-(κ * (pdist x (p.links k).1 : ℝ))) +
      Real.exp (-(κ * (pdist x (p.links k).tgt : ℝ)))) ≤
      2 * (Fintype.card {ij : Dir × Dir // ij.1 < ij.2} * YMFlow.Lib.Graphs.B1 (κ / 4) ^ 4) := by
    intro k
    rw [Finset.sum_add_distrib, two_mul]
    exact add_le_add (sum_shift_le hκ x _ (links_shift k)) (sum_shift_le hκ x _ (tgt_shift k))
  refine (Finset.sum_le_sum fun k _ => h2 k).trans (le_of_eq ?_)
  simp [plaqSum]
  ring

theorem plaqSum_nonneg {κ : ℝ} (hκ : 0 < κ) : 0 ≤ plaqSum κ :=
  (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans
    (sum_plaq_exp_le hκ (0 : Pt (Torus 1)))

/-- The weighted sum of the plaquettes when `|U(p)| ≤ t` for the plaquettes with `κ dist(x,p) ≤ λ`
(13:74): the far plaquettes have `|U(p)| ≤ 2` and weight at most `e^{-λ}`. -/
theorem sum_plaq_le {κ lam t : ℝ} (hκ : 0 < κ) (ht : 0 ≤ t) (U : Field (Torus L) (SU N))
    (x : Pt (Torus L)) (h : ∀ p, κ * (M456.plaqVertDist x p : ℝ) ≤ lam → absSU (hol U p) ≤ t) :
    ∑ p : Plaq (Torus L), Real.exp (-(2 * κ * (M456.plaqVertDist x p : ℝ))) * absSU (hol U p) ≤
      plaqSum κ * (t + 2 * Real.exp (-lam)) := by
  have hb : 0 ≤ t + 2 * Real.exp (-lam) := by positivity
  calc _ ≤ ∑ p : Plaq (Torus L), Real.exp (-(κ * (M456.plaqVertDist x p : ℝ))) *
        (t + 2 * Real.exp (-lam)) := by
        refine Finset.sum_le_sum fun p _ => ?_
        set d : ℝ := κ * (M456.plaqVertDist x p : ℝ) with hd
        have hd0 : 0 ≤ d := by positivity
        have e : Real.exp (-(2 * κ * (M456.plaqVertDist x p : ℝ))) = Real.exp (-d) * Real.exp (-d) := by
          rw [← Real.exp_add, hd]; ring_nf
        rw [e, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have h0 := YMFlow.Lib.Misc.absSU_nonneg' (hol U p)
        rcases le_or_gt d lam with hn | hf
        · have h1 := h p hn
          have h2 : Real.exp (-d) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
          nlinarith [Real.exp_pos (-lam)]
        · have h1 := YMFlow.Lib.Misc.absSU_le_two (hol U p)
          have h2 : Real.exp (-d) ≤ Real.exp (-lam) := Real.exp_le_exp.2 (by linarith)
          nlinarith [Real.exp_pos (-lam), Real.exp_pos (-d)]
    _ = (∑ p : Plaq (Torus L), Real.exp (-(κ * (M456.plaqVertDist x p : ℝ)))) *
        (t + 2 * Real.exp (-lam)) := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (sum_plaq_exp_le hκ x) hb

open Classical in
/-- The number of plaquettes with `κ dist(x,p) ≤ λ` is at most `C e^λ`. -/
theorem card_near_le {κ lam : ℝ} (hκ : 0 < κ) (x : Pt (Torus L)) :
    ((Finset.univ.filter fun p : Plaq (Torus L) => κ * (M456.plaqVertDist x p : ℝ) ≤ lam).card : ℝ) ≤
      plaqSum κ * Real.exp lam := by
  have h1 : ((Finset.univ.filter fun p : Plaq (Torus L) =>
      κ * (M456.plaqVertDist x p : ℝ) ≤ lam).card : ℝ) * Real.exp (-lam) ≤ plaqSum κ := by
    rw [← nsmul_eq_mul]
    refine (Finset.card_nsmul_le_sum _ (fun p => Real.exp (-(κ * (M456.plaqVertDist x p : ℝ)))) _
      fun p hp => ?_).trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ => (Real.exp_pos _).le).trans (sum_plaq_exp_le hκ x))
    have := (Finset.mem_filter.1 hp).2
    exact Real.exp_le_exp.2 (by linarith)
  calc _ = ((Finset.univ.filter fun p : Plaq (Torus L) =>
      κ * (M456.plaqVertDist x p : ℝ) ≤ lam).card : ℝ) * Real.exp (-lam) * Real.exp lam := by
        rw [mul_assoc, ← Real.exp_add]; simp
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

open Classical in
theorem card_cube_le (a : Pt (Torus L)) (s : ℕ) :
    (Finset.univ.filter fun x : Pt (Torus L) => x ∈ torusCube a s).card ≤ (s + 1) ^ 4 := by
  have h := Finset.card_le_card_of_injOn (s := Finset.univ.filter fun x : Pt (Torus L) => x ∈ torusCube a s)
    (t := Fintype.piFinset fun _ : Dir => Finset.range (s + 1)) (fun x i => (x i - a i : Torus L).val)
    (fun x hx => by
      have hx' : x ∈ torusCube a s := (Finset.mem_filter.1 hx).2
      exact Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le (hx' i)))
    (fun x _ y _ hxy => by
      funext i
      exact sub_left_injective (ZMod.val_injective _ (congrFun hxy i)))
  simpa [Fintype.card_piFinset] using h

open Classical in
/-- The number of pairs of an internal link of the cube and a basis element. -/
theorem card_internal_le (a : Pt (Torus L)) (s : ℕ) :
    (Finset.univ.filter fun i : LinkIdx L N => i.1 ∈ internalLinks (torusCube a s)).card ≤
      (s + 1) ^ 4 * 4 * Fintype.card (LieIdx N) := by
  have h : (Finset.univ.filter fun i : LinkIdx L N => i.1 ∈ internalLinks (torusCube a s)) ⊆
      ((Finset.univ.filter fun x : Pt (Torus L) => x ∈ torusCube a s) ×ˢ (Finset.univ : Finset Dir)) ×ˢ
        (Finset.univ : Finset (LieIdx N)) := by
    intro i hi
    have := (Finset.mem_filter.1 hi).2.1
    simp [this]
  refine (Finset.card_le_card h).trans ?_
  rw [Finset.card_product, Finset.card_product, Finset.card_univ, Finset.card_univ, Fintype.card_fin]
  have := card_cube_le a s
  gcongr

end YMFlow.M456.Proofs.TheoremD
