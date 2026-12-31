module

public import YMFlow.M2.Proofs.OnEvent.GaussFin
public import YMFlow.M2.Proofs.OnEvent.CubeT
public import YMFlow.M2.Proofs.OnEvent.Asym
public import YMFlow.Lib.Misc.Misc01

/-!
# OnEvent: the geometry of the comparison of `E[𝓡(JB+Z)]`, and the size of its errors (09:322-334)

* `geo_of`: with the radii `(log β)^5` the cube of radius `R_Y ≥ ((log β)^6-1)/2` contains all which matters.
* `sm_gauss`: the errors of `gauss_sum` are smaller than every power of `β`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.OnEvent

open MeasureTheory Finset YMFlow YMFlow.M2

theorem pd_inCube {x o : Pt ℤ} {R : ℕ} : InCube o R x ↔ pdist x o ≤ R := by
  unfold InCube pdist
  rw [Finset.sup_le_iff]
  refine forall_congr' fun α => ?_
  rw [show CoordAbs.cabs (x α - o α) = (x α - o α).natAbs from rfl, Int.abs_eq_natAbs]
  exact Int.ofNat_le.trans ⟨fun h _ => h, fun h => h (Finset.mem_univ α)⟩

theorem pd_coarse (b : ℕ) (x y : Pt ℤ) : pdist (coarseZ b x) (coarseZ b y) = b * pdist x y := by
  have h : ∀ α : Dir, CoordAbs.cabs (coarseZ b x α - coarseZ b y α) = b * CoordAbs.cabs (x α - y α) := fun α => by
    show ((b : ℤ) * x α - (b : ℤ) * y α).natAbs = b * (x α - y α).natAbs
    rw [← mul_sub, Int.natAbs_mul, Int.natAbs_natCast]
  unfold pdist
  simp only [h]
  exact (Finset.apply_sup_eq_sup_comp (fun k : ℕ => b * k) (fun x y => Nat.mul_max_mul_left b x y |>.symm) (mul_zero b)).symm

theorem pd_coarse_ge {b : ℕ} (hb : 0 < b) (x y : Pt ℤ) :
    (pdist x y : ℝ) ≤ pdist (coarseZ b x) (coarseZ b y) := by
  rw [pd_coarse]
  exact_mod_cast Nat.le_mul_of_pos_left _ hb

theorem pd_tgt (e : Link ℤ) {o : Pt ℤ} {R : ℕ} (h : InCube o R e.1) : InCube o (R + 1) e.tgt := fun α => by
  have h1 := h α
  have h2 : |unit (R := ℤ) e.2 α| ≤ 1 := by
    unfold unit
    by_cases h : α = e.2 <;> simp [h]
  have h3 : e.tgt α - o α = (e.1 α - o α) + unit (R := ℤ) e.2 α := by rw [tgt_apply, Pi.add_apply]; ring
  rw [h3]
  push_cast
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

variable {N : ℕ} {Lc Lf : ℕ+}

/-- The fine links near the first coarse link. -/
def nearT (b : ℕ) (x : Pt ℤ) (l : ℝ) : Finset (Link ℤ) := cubeL (coarseZ b x) (⌈2 * l ^ 5⌉₊ + 1)

theorem geo_of {b RY : ℕ} {o : Pt ℤ} {l P : ℝ} (hl : 12 ≤ l) (hb : 0 < b) (hlb : 2 * (b : ℝ) ≤ l)
    (hL : (Lf : ℕ) = b * Lc) (hRY : l ^ 6 ≤ 2 * (RY : ℝ) + 1) (hside : 2 * RY + 1 < (Lc : ℕ)) {j : ℕ}
    {es : Fin (j + 1) → Link ℤ} (hes : ∀ i, (pdist (es i).1 o : ℝ) ≤ l ^ 4) {B : Field (Torus Lc) (Lie N)}
    (hB : ∀ g, ¬ LinkOfCubeT (proj Lc o) RY g → B g = 0) (hP : 0 ≤ P) (hBP : ∀ f, ‖B f‖ ≤ P) :
    Geo (Lc := Lc) b Lf es B (cubeLift o RY B) (nearT b (es 0).1 l) (l ^ 5) (l ^ 5) (3 * l ^ 5) (l ^ 5) (l ^ 5) P := by
  have h0 : 0 ≤ l := by linarith
  have h45 : 12 * l ^ 4 ≤ l ^ 5 := by rw [pow_succ l 4]; nlinarith [pow_nonneg h0 4]
  have h56 : 12 * l ^ 5 ≤ l ^ 6 := by rw [pow_succ l 5]; nlinarith [pow_nonneg h0 5]
  have h4 : 1 ≤ l ^ 4 := one_le_pow₀ (by linarith)
  have hce := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * l ^ 5)
  have hsd : 2 * (RY : ℝ) + 1 < ((Lc : ℕ) : ℝ) := by exact_mod_cast hside
  have hLf : ((Lc : ℕ) : ℝ) ≤ ((Lf : ℕ) : ℝ) := by
    rw [hL]; exact_mod_cast Nat.le_mul_of_pos_left _ hb
  have hT : ∀ f ∈ nearT b (es 0).1 l, (pdist f.1 (coarseZ b (es 0).1) : ℝ) ≤ 3 * l ^ 5 := fun f hf => by
    have h1 : (pdist f.1 (coarseZ b (es 0).1) : ℝ) ≤ ((⌈2 * l ^ 5⌉₊ + 1 : ℕ) : ℝ) :=
      by exact_mod_cast pd_inCube.1 (mem_cubeL.1 hf).1
    push_cast at h1
    linarith
  refine ⟨by positivity, by positivity, hP, hBP, cubeLift_le o RY hP hBP, hT, fun f hf => ?_, fun f hf g hg => ?_,
    fun i => ?_, by linarith, by linarith⟩
  · have h1 : pdist f.1 (coarseZ b (es 0).1) ≤ ⌈2 * l ^ 5⌉₊ := by
      have := Nat.le_ceil (2 * l ^ 5)
      exact_mod_cast (show (pdist f.1 (coarseZ b (es 0).1) : ℝ) ≤ ⌈2 * l ^ 5⌉₊ by linarith)
    have h2 := pd_inCube.2 h1
    exact mem_cubeL.2 ⟨fun α => (h2 α).trans (by push_cast; linarith), pd_tgt f h2⟩
  · refine periodic_eq_cubeLift hside (r := RY) (by omega) hB (pd_inCube.2 ?_)
    have h1 := pd_tri (coarseZ b g.1) f.1 (coarseZ b (es 0).1)
    rw [pd_comm (coarseZ b g.1) f.1] at h1
    have h2 := pd_coarse_ge hb g.1 (es 0).1
    have h3 := pd_tri g.1 (es 0).1 o
    exact_mod_cast (show (pdist g.1 o : ℝ) ≤ RY by linarith [hT f hf, hes 0])
  · have h1 := pd_tri (es 0).1 o (es i).1
    rw [pd_comm o] at h1
    have h2 : (pdist (coarseZ b (es 0).1) (coarseZ b (es i).1) : ℝ) = b * pdist (es 0).1 (es i).1 := by
      exact_mod_cast pd_coarse b _ _
    rw [h2]
    have h3 : (pdist (es 0).1 (es i).1 : ℝ) ≤ 2 * l ^ 4 := by linarith [hes 0, hes i]
    calc (b : ℝ) * pdist (es 0).1 (es i).1 ≤ b * (2 * l ^ 4) := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
      _ = (2 * b) * l ^ 4 := by ring
      _ ≤ l * l ^ 4 := mul_le_mul_of_nonneg_right hlb (by positivity)
      _ = l ^ 5 := by ring

/-- The number of the near links. -/
theorem card_nearT (b : ℕ) (x : Pt ℤ) {l : ℝ} (hl : 1 ≤ l) :
    (Fintype.card (nearT b x l × LieIdx N) : ℝ) ≤ (4 * l ^ 5 + 5) ^ 4 * 4 * Fintype.card (LieIdx N) := by
  have h2 : Fintype.card (nearT b x l × LieIdx N) = (nearT b x l).card * Fintype.card (LieIdx N) := by
    rw [Fintype.card_prod, Fintype.card_coe]
  rw [h2, Nat.cast_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have h1 : ((nearT b x l).card : ℝ) ≤ (2 * ((⌈2 * l ^ 5⌉₊ : ℝ) + 1) + 1) ^ 4 * 4 := by
    have := (Nat.cast_le (α := ℝ)).2 (card_cubeL (coarseZ b x) (⌈2 * l ^ 5⌉₊ + 1))
    push_cast at this
    exact this
  have hce := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * l ^ 5)
  refine h1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) 4) (by norm_num))

/-- `eL` is increasing in the number of the near links. -/
theorem eL_mono {c₀ C₀ β a C R ρ₁ P₀ n n' : ℝ} (j : ℕ) (hM : 0 ≤ C₀ * β ^ C₀) (hC : 0 ≤ C) (hn : 0 ≤ n)
    (h : n ≤ n') : eL c₀ C₀ β a C R ρ₁ P₀ n j ≤ eL c₀ C₀ β a C R ρ₁ P₀ n' j := by
  have h0 : 0 ≤ efb c₀ C₀ β 0 := mul_nonneg hM (Real.exp_pos _).le
  have hδ : 0 ≤ dK a C ρ₁ := mul_nonneg (mul_nonneg hC (Real.exp_pos _).le) (Lib.Misc.S_nonneg a)
  have hm : 0 ≤ mJ a C ^ j := pow_nonneg (by linarith [mJ_one (a := a) hC]) _
  have hg := gm_nonneg
  have hn' := hn.trans h
  unfold eL eT
  gcongr

theorem efb_zero (c₀ C₀ β : ℝ) : efb c₀ C₀ β 0 = C₀ * β ^ C₀ := by simp [efb]

theorem sm_gauss {c₀ a : ℝ} (hc₀ : 0 < c₀) (ha : 0 < a) (C₀ C D k : ℝ) (hD : 0 ≤ D) (j : ℕ) :
    Sm fun β => C * Lib.Misc.S a * eL c₀ C₀ β a C (Real.log β ^ 5) (Real.log β ^ 5) (Real.log β ^ D)
      ((4 * Real.log β ^ 5 + 5) ^ 4 * 4 * k) j +
      C * Real.exp (-(a * Real.log β ^ 5)) * Lib.Misc.S a * (2 * (mJ a C ^ j * efb c₀ C₀ β 0)) := by
  have hE : Pb fun β => efb c₀ C₀ β 0 := by simpa only [efb_zero] using (Pb.const C₀).mul (Pb.rpow C₀)
  have hR : Sm fun β => efb c₀ C₀ β (Real.log β ^ 5) := by
    simpa only [efb] using (sm_exp hc₀).pb_mul ((Pb.const C₀).mul (Pb.rpow C₀))
  have hK : Sm fun β => dK a C (Real.log β ^ 5) := by
    simpa only [dK] using ((sm_exp' ha).pb_mul (Pb.const C)).mul_pb (Pb.const (Lib.Misc.S a))
  have hl5 := Pb.log.pow 5
  have hn : Pb fun β => (4 * Real.log β ^ 5 + 5) ^ 4 * 4 * k :=
    (((((Pb.const 4).mul hl5).add (Pb.const 5)).pow 4).mul (Pb.const 4)).mul (Pb.const k)
  have hT : Sm fun β => eT c₀ C₀ β a C (Real.log β ^ 5) (Real.log β ^ 5) (Real.log β ^ D)
      ((4 * Real.log β ^ 5 + 5) ^ 4 * 4 * k) := by
    unfold eT
    refine ((hR.pb_mul (Pb.const 4)).add ((hK.mul_pb ((Pb.const 2).mul (Pb.logr D hD))).pb_mul hE)).add ?_
    exact (((((hK.pb_mul (hn.add (Pb.const 1))).sqrt).mul_pb (Pb.const gm)).pb_mul hn).pb_mul hE).pb_mul (Pb.const 2)
  have hL : Sm fun β => eL c₀ C₀ β a C (Real.log β ^ 5) (Real.log β ^ 5) (Real.log β ^ D)
      ((4 * Real.log β ^ 5 + 5) ^ 4 * 4 * k) j := by
    unfold eL
    exact ((hT.pb_mul (Pb.const _)).add ((hK.pb_mul (Pb.const _)).mul_pb hE)).add (hR.pb_mul (Pb.const _))
  exact (hL.pb_mul (Pb.const _)).add ((((sm_exp' ha).pb_mul (Pb.const C)).mul_pb (Pb.const _)).mul_pb
    ((Pb.const 2).mul ((Pb.const _).mul hE)))

end YMFlow.M2.Proofs.OnEvent
