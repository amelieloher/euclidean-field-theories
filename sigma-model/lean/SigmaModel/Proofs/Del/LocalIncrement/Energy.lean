module

public import SigmaModel.Proofs.Del.LocalIncrement.Cell
public import SigmaModel.Proofs.Del.LocalIncrement.Window
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Bond energy in a window and the affine interpolant, for `DelLocalIncrement` (P2:L4461–4480)

The affine interpolant of a lattice sample has constant derivative on the two triangles of a
cell. Integrating over the cells of a window inside a disk bounds the squared bond differences
in the window by the Dirichlet energy on the disk.
-/

public section

namespace SigmaModel.DelLocalIncrement

open Compact Stiff Del MeasureTheory Set

variable {R : ℕ} [NeZero R]

/-- The open cell with lower left corner `h c`. -/
private def openCell (h : ℝ) (c : ℤ × ℤ) : Set E2 :=
  {z | z 0 ∈ Ioo (h*c.1) (h*c.1+h) ∧ z 1 ∈ Ioo (h*c.2) (h*c.2+h)}

private def lowerTri (h : ℝ) (c : ℤ × ℤ) : Set E2 :=
  openCell h c ∩ {z | z 0 + z 1 < h*c.1+h*c.2+h}

private def upperTri (h : ℝ) (c : ℤ × ℤ) : Set E2 :=
  openCell h c ∩ {z | h*c.1+h*c.2+h < z 0 + z 1}

private theorem openCell_isOpen (h : ℝ) (c : ℤ × ℤ) : IsOpen (openCell h c) := by
  have c0 : Continuous fun w : E2 => w 0 := PiLp.continuous_apply 2 _ 0
  have c1 : Continuous fun w : E2 => w 1 := PiLp.continuous_apply 2 _ 1
  exact (isOpen_Ioo.preimage c0).inter (isOpen_Ioo.preimage c1)

private theorem lowerTri_isOpen (h : ℝ) (c : ℤ × ℤ) : IsOpen (lowerTri h c) := by
  have c0 : Continuous fun w : E2 => w 0 := PiLp.continuous_apply 2 _ 0
  have c1 : Continuous fun w : E2 => w 1 := PiLp.continuous_apply 2 _ 1
  exact (openCell_isOpen h c).inter (isOpen_lt (c0.add c1) continuous_const)

private theorem upperTri_isOpen (h : ℝ) (c : ℤ × ℤ) : IsOpen (upperTri h c) := by
  have c0 : Continuous fun w : E2 => w 0 := PiLp.continuous_apply 2 _ 0
  have c1 : Continuous fun w : E2 => w 1 := PiLp.continuous_apply 2 _ 1
  exact (openCell_isOpen h c).inter (isOpen_lt continuous_const (c0.add c1))

/-- The two open triangles cover the cell up to the diagonal. -/
private theorem tri_union_ae (h : ℝ) (c : ℤ × ℤ) :
    (lowerTri h c ∪ upperTri h c : Set E2) =ᵐ[volume] openCell h c := by
  refine Filter.eventuallyEqSet_iff.mpr ?_
  filter_upwards [ae_generic h] with z hz
  have hd : z 0 + z 1 ≠ h*c.1+h*c.2+h := by
    have := (hz (c.1+c.2+1)).2.2
    push_cast at this
    intro he
    exact this (by rw [he]; ring)
  constructor
  · rintro (a | a) <;> exact a.1
  · intro a
    rcases lt_or_gt_of_ne hd with l | u
    · exact Or.inl ⟨a, l⟩
    · exact Or.inr ⟨a, u⟩

private theorem volume_openCell {h : ℝ} (hh : 0 ≤ h) (c : ℤ × ℤ) :
    volume.real (openCell h c) = h^2 := by
  let a : Fin 2 → ℝ := ![h*c.1, h*c.2]
  have he : (WithLp.toLp 2 : (Fin 2 → ℝ) → E2) ⁻¹' openCell h c =
      univ.pi fun i => Ioo (a i) (a i + h) := by
    ext z
    rw [mem_preimage, mem_univ_pi, Fin.forall_fin_two]
    exact Iff.rfl
  have hm := PiLp.volume_preserving_toLp (Fin 2)
  rw [measureReal_def,
    ← hm.measure_preimage (openCell_isOpen h c).measurableSet.nullMeasurableSet, he,
    Real.volume_pi_Ioo_toReal]
  · simp [a, sq]
  · intro i; simp [hh]

private theorem volume_tri {h : ℝ} (hh : 0 < h) (c : ℤ × ℤ) :
    volume.real (lowerTri h c) = h^2/2 ∧ volume.real (upperTri h c) = h^2/2 := by
  let v : E2 := WithLp.toLp 2 ![h*(2*c.1+1), h*(2*c.2+1)]
  have v0 : v 0 = h*(2*c.1+1) := rfl
  have v1 : v 1 = h*(2*c.2+1) := rfl
  have hr : (fun z : E2 => v - z) ⁻¹' lowerTri h c = upperTri h c := by
    ext z
    have e0 : (v - z) 0 = v 0 - z 0 := rfl
    have e1 : (v - z) 1 = v 1 - z 1 := rfl
    simp only [mem_preimage, lowerTri, upperTri, openCell, mem_inter_iff, mem_ofPred_eq, mem_Ioo,
      e0, e1, v0, v1]
    constructor <;> rintro ⟨⟨⟨a, b⟩, ⟨d, e⟩⟩, f⟩ <;>
      exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, by linarith⟩
  have hsym : volume.real (upperTri h c) = volume.real (lowerTri h c) := by
    have hm : MeasurePreserving (fun z : E2 => v - z) :=
      Measure.measurePreserving_sub_left volume v
    rw [← hr, measureReal_def, measureReal_def,
      hm.measure_preimage (lowerTri_isOpen h c).measurableSet.nullMeasurableSet]
  have hdis : Disjoint (lowerTri h c) (upperTri h c) := by
    refine Set.disjoint_left.mpr fun z a b => ?_
    have a2 : z 0 + z 1 < h*c.1+h*c.2+h := a.2
    have b2 : h*c.1+h*c.2+h < z 0 + z 1 := b.2
    linarith
  have hun := tri_union_ae h c
  have hfin : volume (openCell h c) ≠ ⊤ := by
    intro htop
    have := volume_openCell hh.le c
    rw [measureReal_def, htop, ENNReal.toReal_top] at this
    exact (pow_pos hh 2).ne this
  have hfl : volume (lowerTri h c) ≠ ⊤ := measure_ne_top_of_subset inter_subset_left hfin
  have hfu : volume (upperTri h c) ≠ ⊤ := measure_ne_top_of_subset inter_subset_left hfin
  have hs := measureReal_union (μ := volume) hdis (upperTri_isOpen h c).measurableSet hfl hfu
  rw [measureReal_congr hun, volume_openCell hh.le, hsym] at hs
  exact ⟨by linarith, by rw [hsym]; linarith⟩

/-- A function which is constant on the two triangles of a cell. -/
private theorem setIntegral_openCell {h : ℝ} (hh : 0 < h) (c : ℤ × ℤ) {G : E2 → ℝ} {A B : ℝ}
    (hG : IntegrableOn G (openCell h c))
    (hl : ∀ z ∈ lowerTri h c, Generic h z → G z = A)
    (hu : ∀ z ∈ upperTri h c, Generic h z → G z = B) :
    ∫ z in openCell h c, G z = h^2/2*A + h^2/2*B := by
  have hdis : Disjoint (lowerTri h c) (upperTri h c) := by
    refine Set.disjoint_left.mpr fun z a b => ?_
    have a2 : z 0 + z 1 < h*c.1+h*c.2+h := a.2
    have b2 : h*c.1+h*c.2+h < z 0 + z 1 := b.2
    linarith
  have hun := tri_union_ae h c
  have hil : IntegrableOn G (lowerTri h c) := hG.mono_set inter_subset_left
  have hiu : IntegrableOn G (upperTri h c) := hG.mono_set inter_subset_left
  rw [← setIntegral_congr_set hun,
    setIntegral_union hdis (upperTri_isOpen h c).measurableSet hil hiu]
  have e1 : ∫ z in lowerTri h c, G z = ∫ _ in lowerTri h c, A := by
    refine setIntegral_congr_ae (lowerTri_isOpen h c).measurableSet ?_
    filter_upwards [ae_generic h] with z hz hm using hl z hm hz
  have e2 : ∫ z in upperTri h c, G z = ∫ _ in upperTri h c, B := by
    refine setIntegral_congr_ae (upperTri_isOpen h c).measurableSet ?_
    filter_upwards [ae_generic h] with z hz hm using hu z hm hz
  rw [e1, e2, setIntegral_const, setIntegral_const, (volume_tri hh c).1, (volume_tri hh c).2,
    smul_eq_mul, smul_eq_mul]

private theorem openCell_disjoint {h : ℝ} (hh : 0 < h) :
    Pairwise (Function.onFun Disjoint (openCell h)) := by
  have key (a b : ℤ) (x : ℝ) (ha : x ∈ Ioo (h*a) (h*a+h)) (hb : x ∈ Ioo (h*b) (h*b+h)) :
      a = b := by
    have h1 : (a:ℝ) < b+1 := by
      have : h*a < h*(b+1) := by linarith [ha.1, hb.2]
      exact lt_of_mul_lt_mul_left this hh.le
    have h2 : (b:ℝ) < a+1 := by
      have : h*b < h*(a+1) := by linarith [hb.1, ha.2]
      exact lt_of_mul_lt_mul_left this hh.le
    have h3 : a < b+1 := by exact_mod_cast h1
    have h4 : b < a+1 := by exact_mod_cast h2
    omega
  intro c d hcd
  refine Set.disjoint_left.mpr fun z a b => hcd ?_
  exact Prod.ext (key _ _ _ a.1 b.1) (key _ _ _ a.2 b.2)

/-- The bond differences with base in a window are bounded by the integral over a disk which
contains the neighbouring cells, when the integrand is the squared derivative of the
interpolant of these differences. -/
theorem sum_ball_le_integral {h r : ℝ} (hh : 0 < h) (hr : 0 ≤ r) (o : Site R R) (N : ℕ)
    (hN : 2*(((N:ℝ)+1)*h)^2 ≤ r^2) (δ : Fin 2 → Site R R → Amb 3) {G : E2 → ℝ}
    (hG0 : ∀ z, 0 ≤ G z) (hG : IntegrableOn G (joinContDisk r))
    (hl : ∀ (m n : ℤ) (z : E2), Generic h z → z 0/h ∈ Ioo (m:ℝ) (m+1) →
      z 1/h ∈ Ioo (n:ℝ) (n+1) → z 0/h - m + (z 1/h - n) < 1 →
      G z = (‖δ 0 (node o m n)‖^2 + ‖δ 1 (node o m n)‖^2)/h^2)
    (hu : ∀ (m n : ℤ) (z : E2), Generic h z → z 0/h ∈ Ioo (m:ℝ) (m+1) →
      z 1/h ∈ Ioo (n:ℝ) (n+1) → 1 < z 0/h - m + (z 1/h - n) →
      G z = (‖δ 0 (node o m (n+1))‖^2 + ‖δ 1 (node o (m+1) n)‖^2)/h^2) :
    ∑ e ∈ Finset.univ.filter (fun e : Bond R => e.1 ∈ Compact.ball o N), ‖δ e.2 e.1‖^2 ≤
      ∫ z in joinContDisk r, G z := by
  classical
  set I := Finset.Icc (-(N:ℤ)) N ×ˢ Finset.Icc (-(N:ℤ)) N with hI
  set J := Finset.Icc (-(N:ℤ)-1) N ×ˢ Finset.Icc (-(N:ℤ)-1) N with hJ
  set d : Fin 2 → ℤ × ℤ → ℝ := fun a c => ‖δ a (node o c.1 c.2)‖^2 with hd
  have hd0 (a c) : 0 ≤ d a c := sq_nonneg _
  have hdiv (c : ℤ) (x : ℝ) (hx : x ∈ Ioo (h*c) (h*c+h)) : x/h ∈ Ioo (c:ℝ) (c+1) := by
    refine ⟨(lt_div_iff₀ hh).mpr ?_, (div_lt_iff₀ hh).mpr ?_⟩
    · rw [mul_comm]; exact hx.1
    · rw [add_mul, one_mul, mul_comm]; exact hx.2
  have hsub (c) (hc : c ∈ J) : openCell h c ⊆ joinContDisk r := by
    rw [hJ, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hc
    intro z hz
    have key (k : ℤ) (x : ℝ) (hk : -(N:ℤ)-1 ≤ k ∧ k ≤ N) (hx : x ∈ Ioo (h*k) (h*k+h)) :
        x^2 ≤ (((N:ℝ)+1)*h)^2 := by
      have h1 : -((N:ℝ)+1) ≤ k := by
        have : -(N:ℤ)-1 ≤ k := hk.1
        have : ((-(N:ℤ)-1 : ℤ) : ℝ) ≤ k := by exact_mod_cast this
        push_cast at this; linarith
      have h2 : (k:ℝ) ≤ N := by exact_mod_cast hk.2
      refine sq_le_sq' ?_ ?_
      · nlinarith [hx.1, mul_le_mul_of_nonneg_left h1 hh.le]
      · nlinarith [hx.2, mul_le_mul_of_nonneg_left h2 hh.le]
    have h0 := key c.1 (z 0) hc.1 hz.1
    have h1 := key c.2 (z 1) hc.2 hz.2
    rw [joinContDisk, Metric.mem_closedBall, dist_zero_right]
    refine (sq_le_sq₀ (norm_nonneg _) hr).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs]
    linarith
  have hcell (c) (hc : c ∈ J) : ∫ z in openCell h c, G z =
      (d 0 c + d 1 c + d 0 (c.1, c.2+1) + d 1 (c.1+1, c.2))/2 := by
    have hsl (z) (hz : z ∈ openCell h c) : z 0/h ∈ Ioo (c.1:ℝ) (c.1+1) ∧
        z 1/h ∈ Ioo (c.2:ℝ) (c.2+1) := ⟨hdiv _ _ hz.1, hdiv _ _ hz.2⟩
    have hsum (z : E2) : z 0/h - c.1 + (z 1/h - c.2) =
        (z 0 + z 1 - (h*c.1+h*c.2+h))/h + 1 := by
      field_simp; ring
    rw [setIntegral_openCell hh c (hG.mono_set (hsub c hc)) (A := (d 0 c + d 1 c)/h^2)
      (B := (d 0 (c.1, c.2+1) + d 1 (c.1+1, c.2))/h^2)]
    · field_simp; ring
    · intro z hz hg
      have hneg : z 0 + z 1 - (h*c.1+h*c.2+h) < 0 := sub_neg.mpr hz.2
      refine hl c.1 c.2 z hg (hsl z hz.1).1 (hsl z hz.1).2 ?_
      rw [hsum]
      linarith [div_neg_of_neg_of_pos hneg hh]
    · intro z hz hg
      have hpos : 0 < z 0 + z 1 - (h*c.1+h*c.2+h) := sub_pos.mpr hz.2
      refine hu c.1 c.2 z hg (hsl z hz.1).1 (hsl z hz.1).2 ?_
      rw [hsum]
      linarith [div_pos hpos hh]
  have hint : ∑ c ∈ J, ∫ z in openCell h c, G z ≤ ∫ z in joinContDisk r, G z := by
    rw [← integral_biUnion_finset J (fun c _ => (openCell_isOpen h c).measurableSet)
      (fun a _ b _ hab => openCell_disjoint hh hab) (fun c hc => hG.mono_set (hsub c hc))]
    exact setIntegral_mono_set hG (Filter.Eventually.of_forall hG0)
      (Filter.Eventually.of_forall (iUnion₂_subset hsub))
  have hmemI (c : ℤ × ℤ) :
      c ∈ I ↔ (-(N:ℤ) ≤ c.1 ∧ c.1 ≤ N) ∧ -(N:ℤ) ≤ c.2 ∧ c.2 ≤ N := by
    rw [hI, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  have hmemJ (c : ℤ × ℤ) :
      c ∈ J ↔ (-(N:ℤ)-1 ≤ c.1 ∧ c.1 ≤ N) ∧ -(N:ℤ)-1 ≤ c.2 ∧ c.2 ≤ N := by
    rw [hJ, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  have hIJ : I ⊆ J := fun c hc => by
    rw [hmemI] at hc; rw [hmemJ]; omega
  have hshift (a : Fin 2) (v : ℤ × ℤ) (hv : ∀ c ∈ I, c - v ∈ J) :
      ∑ c ∈ I, d a c ≤ ∑ c ∈ J, d a (c + v) := by
    have h1 : ∑ c ∈ I, d a c = ∑ c ∈ I.image (fun c => c - v), d a (c + v) := by
      rw [Finset.sum_image fun x _ y _ hxy => sub_left_injective hxy]
      simp only [sub_add_cancel]
    rw [h1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hv)
      fun _ _ _ => hd0 _ _
  have h1 : ∑ c ∈ I, d 0 c ≤ ∑ c ∈ J, d 0 (c.1, c.2+1) := by
    refine (hshift 0 (0,1) fun c hc => ?_).trans_eq (Finset.sum_congr rfl fun c _ => ?_)
    · rw [hmemI] at hc; rw [hmemJ, Prod.fst_sub, Prod.snd_sub]; dsimp only; omega
    · exact congrArg (d 0) (Prod.ext (add_zero _) rfl)
  have h2 : ∑ c ∈ I, d 1 c ≤ ∑ c ∈ J, d 1 (c.1+1, c.2) := by
    refine (hshift 1 (1,0) fun c hc => ?_).trans_eq (Finset.sum_congr rfl fun c _ => ?_)
    · rw [hmemI] at hc; rw [hmemJ, Prod.fst_sub, Prod.snd_sub]; dsimp only; omega
    · exact congrArg (d 1) (Prod.ext rfl (add_zero _))
  have h3 (a : Fin 2) : ∑ c ∈ I, d a c ≤ ∑ c ∈ J, d a c :=
    Finset.sum_le_sum_of_subset_of_nonneg hIJ fun _ _ _ => hd0 _ _
  have hcover : ∑ e ∈ Finset.univ.filter (fun e : Bond R => e.1 ∈ Compact.ball o N),
      ‖δ e.2 e.1‖^2 ≤ ∑ c ∈ I, (d 0 c + d 1 c) := by
    have he : Finset.univ.filter (fun e : Bond R => e.1 ∈ Compact.ball o N) =
        Compact.ball o N ×ˢ Finset.univ := by
      ext e; simp
    rw [he, Finset.sum_product]
    simp only [Fin.sum_univ_two]
    have hb : Compact.ball o N ⊆ I.image (fun c => node o c.1 c.2) := by
      intro x hx
      rw [mem_ball_iff] at hx
      refine Finset.mem_image.mpr ⟨((x.1-o.1).valMinAbs, (x.2-o.2).valMinAbs), ?_, ?_⟩
      · rw [hmemI]; dsimp only; omega
      · simp only [node, ZMod.coe_valMinAbs]
        exact Prod.ext (add_sub_cancel _ _) (add_sub_cancel _ _)
    refine (Finset.sum_le_sum_of_subset_of_nonneg hb fun _ _ _ => by positivity).trans ?_
    exact Finset.sum_image_le_of_nonneg fun _ _ => by positivity
  refine hcover.trans (le_trans ?_ hint)
  rw [Finset.sum_congr rfl hcell, ← Finset.sum_div]
  simp only [Finset.sum_add_distrib]
  linarith [h3 0, h3 1]

omit [NeZero R] in
/-- The derivative in one cell of a function affine near `z` in the cell coordinates. -/
private theorem fderiv_of_affine {h : ℝ} {f : E2 → Amb 3} {z : E2} (c G0 G1 : Amb 3)
    (he : ∀ᶠ w in nhds z, f w = c + (w 0/h) • G0 + (w 1/h) • G1) (a : Fin 2) :
    fderiv ℝ f z (EuclideanSpace.single a 1) = h⁻¹ • (![G0, G1] a) := by
  have d : ∀ i : Fin 2, HasFDerivAt (fun w : E2 => w i/h)
      (h⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) i) z := by
    intro i
    have := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := z)).const_mul h⁻¹
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
    simp [div_eq_inv_mul]
  have D := (((d 0).smul_const G0).const_add c).add ((d 1).smul_const G1)
  have D' := D.congr_of_eventuallyEq he
  rw [D'.fderiv]
  fin_cases a <;> simp

private theorem box_nhds {h : ℝ} {z : E2} {m n : ℤ} (h0 : z 0/h ∈ Ioo (m:ℝ) (m+1))
    (h1 : z 1/h ∈ Ioo (n:ℝ) (n+1)) :
    ∀ᶠ w in nhds z, w 0/h ∈ Ioo (m:ℝ) (m+1) ∧ w 1/h ∈ Ioo (n:ℝ) (n+1) := by
  have c0 : Continuous fun w : E2 => w 0/h := (PiLp.continuous_apply 2 _ 0).div_const _
  have c1 : Continuous fun w : E2 => w 1/h := (PiLp.continuous_apply 2 _ 1).div_const _
  exact Filter.inter_mem (c0.continuousAt.preimage_mem_nhds (Ioo_mem_nhds h0.1 h0.2))
    (c1.continuousAt.preimage_mem_nhds (Ioo_mem_nhds h1.1 h1.2))

private theorem fderiv_lower {h : ℝ} (o : Site R R) (q : Spins R 3) {z : E2} {m n : ℤ}
    (h0 : z 0/h ∈ Ioo (m:ℝ) (m+1)) (h1 : z 1/h ∈ Ioo (n:ℝ) (n+1))
    (hs : z 0/h - m + (z 1/h - n) < 1) (a : Fin 2) :
    fderiv ℝ (affineField h o q) z (EuclideanSpace.single a 1) =
      h⁻¹ • diff q a (node o m n) := by
  have c0 : Continuous fun w : E2 => w 0/h := (PiLp.continuous_apply 2 _ 0).div_const _
  have c1 : Continuous fun w : E2 => w 1/h := (PiLp.continuous_apply 2 _ 1).div_const _
  have ev : ∀ᶠ w in nhds z, w 0/h - m + (w 1/h - n) < 1 :=
    (isOpen_lt ((c0.sub continuous_const).add (c1.sub continuous_const))
      continuous_const).mem_nhds hs
  rw [fderiv_of_affine (h := h) ((q (node o m n) : Amb 3) - (m:ℝ) • diff q 0 (node o m n) -
    (n:ℝ) • diff q 1 (node o m n)) (diff q 0 (node o m n)) (diff q 1 (node o m n))]
  · fin_cases a <;> rfl
  filter_upwards [box_nhds h0 h1, ev] with w hw hl
  rw [affineField_open h o q hw.1 hw.2, cell, max_eq_right (by linarith)]
  module

private theorem fderiv_upper {h : ℝ} (o : Site R R) (q : Spins R 3) {z : E2} {m n : ℤ}
    (h0 : z 0/h ∈ Ioo (m:ℝ) (m+1)) (h1 : z 1/h ∈ Ioo (n:ℝ) (n+1))
    (hs : 1 < z 0/h - m + (z 1/h - n)) (a : Fin 2) :
    fderiv ℝ (affineField h o q) z (EuclideanSpace.single a 1) =
      h⁻¹ • diff q a (![node o m (n+1), node o (m+1) n] a) := by
  have c0 : Continuous fun w : E2 => w 0/h := (PiLp.continuous_apply 2 _ 0).div_const _
  have c1 : Continuous fun w : E2 => w 1/h := (PiLp.continuous_apply 2 _ 1).div_const _
  have ev : ∀ᶠ w in nhds z, 1 < w 0/h - m + (w 1/h - n) :=
    (isOpen_lt continuous_const
      ((c0.sub continuous_const).add (c1.sub continuous_const))).mem_nhds hs
  set p := node o m n with hp
  set G0 := diff q 0 (p+latticeStep 1) with hG0
  set G1 := diff q 1 (p+latticeStep 0) with hG1
  have hG : diff q 1 p + (diff q 0 (p+latticeStep 1) - diff q 0 p) = G1 := by
    simp only [hG1, diff, add_right_comm p (latticeStep 1)]
    abel
  rw [fderiv_of_affine (h := h) ((q p : Amb 3) - (m:ℝ) • G0 - (n:ℝ) • G1 -
    (diff q 0 (p+latticeStep 1) - diff q 0 p)) G0 G1]
  · rw [node_top, node_right]
    fin_cases a <;> rfl
  filter_upwards [box_nhds h0 h1, ev] with w hw hl
  rw [affineField_open h o q hw.1 hw.2, ← hp, cell, max_eq_left (by linarith), ← hG,
    hG0]
  module

/-- Off the grid lines and the diagonals the derivative is at most `2/h`. -/
private theorem norm_fderiv_generic_le {h : ℝ} (hh : 0 < h) (o : Site R R) (q : Spins R 3)
    {z : E2} (hz : Generic h z) (a : Fin 2) :
    ‖fderiv ℝ (affineField h o q) z (EuclideanSpace.single a 1)‖ ≤ 2/h := by
  have strict (i : Fin 2) (hi : ∀ k : ℤ, z i ≠ h*k) :
      z i/h ∈ Ioo (⌊z i/h⌋ : ℝ) (⌊z i/h⌋+1) := by
    refine ⟨lt_of_le_of_ne (Int.floor_le _) fun he => hi ⌊z i/h⌋ ?_, Int.lt_floor_add_one _⟩
    rw [he, mul_div_cancel₀ _ hh.ne']
  have s0 := strict 0 fun k => (hz k).1
  have s1 := strict 1 fun k => (hz k).2.1
  have sd : z 0/h - ⌊z 0/h⌋ + (z 1/h - ⌊z 1/h⌋) ≠ 1 := by
    intro he
    refine (hz (⌊z 0/h⌋+⌊z 1/h⌋+1)).2.2 ?_
    have : z 0/h + z 1/h = ((⌊z 0/h⌋+⌊z 1/h⌋+1 : ℤ) : ℝ) := by push_cast; linarith
    rw [← this, ← add_div, mul_div_cancel₀ _ hh.ne']
  have hb (p : Site R R) : ‖h⁻¹ • diff q a p‖ ≤ 2/h := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (norm_diff_le_two q a p) hh.le
  rcases lt_or_gt_of_ne sd with low | up
  · rw [fderiv_lower o q s0 s1 low]
    exact hb _
  · rw [fderiv_upper o q s0 s1 up]
    exact hb _

/-- The derivative is bounded almost everywhere, so its squared differences are integrable. -/
private theorem integrableOn_sq {h : ℝ} (hh : 0 < h) (o : Site R R) (q q' : Spins R 3)
    (r : ℝ) : IntegrableOn (fun z => ∑ a : Fin 2,
      ‖(fderiv ℝ (affineField h o q) z - fderiv ℝ (affineField h o q') z)
        (EuclideanSpace.single a 1)‖^2) (joinContDisk r) := by
  refine Measure.integrableOn_of_bounded (M := ∑ _a : Fin 2, (2/h+2/h)^2)
    (ne_of_lt ((isCompact_closedBall (0 : E2) r).measure_lt_top)) ?_ ?_
  · refine (Finset.measurable_fun_sum _ fun a _ => ?_).aestronglyMeasurable
    exact ((measurable_fderiv_apply_const ℝ (affineField h o q) _).sub
      (measurable_fderiv_apply_const ℝ (affineField h o q') _)).norm.pow_const 2
  · refine ae_restrict_of_ae ?_
    filter_upwards [ae_generic h] with z hz
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    refine Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [sub_apply]
    exact (norm_sub_le _ _).trans (add_le_add (norm_fderiv_generic_le hh o q hz a)
      (norm_fderiv_generic_le hh o q' hz a))

/-- The squared chords of `q` with base in a window, by the Dirichlet energy on a disk. -/
theorem sum_chord_sq_le_energy {h r : ℝ} (hh : 0 < h) (hr : 0 ≤ r) (o : Site R R) (N : ℕ)
    (hN : 2*(((N:ℝ)+1)*h)^2 ≤ r^2) (q : Spins R 3) :
    ∑ e ∈ Finset.univ.filter (fun e : Bond R => e.1 ∈ Compact.ball o N), chord q e ^ 2 ≤
      2 * joinContEnergy (affineField h o q) (joinContDisk r) := by
  set G : E2 → ℝ := fun z => ∑ a : Fin 2,
    ‖fderiv ℝ (affineField h o q) z (EuclideanSpace.single a 1)‖^2 with hG
  have hint : IntegrableOn G (joinContDisk r) := by
    refine Measure.integrableOn_of_bounded (M := ∑ _a : Fin 2, (2/h)^2)
      (ne_of_lt ((isCompact_closedBall (0 : E2) r).measure_lt_top)) ?_ ?_
    · exact (Finset.measurable_fun_sum _ fun a _ =>
        (measurable_fderiv_apply_const ℝ (affineField h o q) _).norm.pow_const
          2).aestronglyMeasurable
    · refine ae_restrict_of_ae ?_
      filter_upwards [ae_generic h] with z hz
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact Finset.sum_le_sum fun a _ =>
        pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_generic_le hh o q hz a) 2
  have he : 2 * joinContEnergy (affineField h o q) (joinContDisk r) =
      ∫ z in joinContDisk r, G z := by
    rw [joinContEnergy, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [insertionEnergyDensity, hG]
    ring
  have hc (e : Bond R) : chord q e = ‖diff q e.2 e.1‖ := by
    have hs : step R R e.2 = latticeStep e.2 := by
      obtain ⟨x, a⟩ := e
      fin_cases a <;> rfl
    rw [chord, norm_sub_rev, Bond.tip, hs]
    rfl
  rw [he]
  simp only [hc]
  have hnorm (a : Fin 2) (p : Site R R) : ‖h⁻¹ • diff q a p‖^2 = ‖diff q a p‖^2/h^2 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
    ring
  refine sum_ball_le_integral hh hr o N hN (diff q)
    (fun z => Finset.sum_nonneg fun _ _ => sq_nonneg _) hint ?_ ?_
  · intro m n z _ h0 h1 hs
    simp only [hG, Fin.sum_univ_two, fderiv_lower o q h0 h1 hs, hnorm]
    ring
  · intro m n z _ h0 h1 hs
    simp only [hG, Fin.sum_univ_two, fderiv_upper o q h0 h1 hs, hnorm, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring

/-- The squared bond differences of the change of the field with base in a window, by the
gradient distance of the interpolants on a disk. -/
theorem sum_diff_sq_le_gradDistance {h r : ℝ} (hh : 0 < h) (hr : 0 ≤ r) (o : Site R R) (N : ℕ)
    (hN : 2*(((N:ℝ)+1)*h)^2 ≤ r^2) (q q' : Spins R 3) :
    ∑ e ∈ Finset.univ.filter (fun e : Bond R => e.1 ∈ Compact.ball o N),
        ‖((q' e.tip : Amb 3) - q e.tip) - ((q' e.1 : Amb 3) - q e.1)‖^2 ≤
      gradDistanceSq r (affineField h o q) (affineField h o q') := by
  set δ : Fin 2 → Site R R → Amb 3 := fun a p => diff q a p - diff q' a p with hδ
  have hc (e : Bond R) :
      ‖((q' e.tip : Amb 3) - q e.tip) - ((q' e.1 : Amb 3) - q e.1)‖ = ‖δ e.2 e.1‖ := by
    have hs : step R R e.2 = latticeStep e.2 := by
      obtain ⟨x, a⟩ := e
      fin_cases a <;> rfl
    rw [norm_sub_rev, Bond.tip, hs]
    congr 1
    simp only [hδ, diff]
    abel
  simp only [hc]
  have hnorm (a : Fin 2) (p : Site R R) :
      ‖h⁻¹ • diff q a p - h⁻¹ • diff q' a p‖^2 = ‖δ a p‖^2/h^2 := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
    simp only [hδ]
    ring
  refine sum_ball_le_integral hh hr o N hN δ
    (fun z => Finset.sum_nonneg fun _ _ => sq_nonneg _) (integrableOn_sq hh o q q' r) ?_ ?_
  · intro m n z _ h0 h1 hs
    simp only [Fin.sum_univ_two, sub_apply, fderiv_lower o q h0 h1 hs,
      fderiv_lower o q' h0 h1 hs, hnorm]
    ring
  · intro m n z _ h0 h1 hs
    simp only [Fin.sum_univ_two, sub_apply, fderiv_upper o q h0 h1 hs,
      fderiv_upper o q' h0 h1 hs, hnorm, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

end SigmaModel.DelLocalIncrement
