module

public import SigmaModel.Statements.Tilt.RectangleMoments
public import SigmaModel.Proofs.Cal.EntropyJoint.Geometry
public import SigmaModel.Proofs.Cal.TestsLimit.Geometry
public import SigmaModel.Proofs.Cost.Tuples.Geometry
import SigmaModel.Proofs.Gap.CutDensity.IntervalDepth
public import SigmaModel.Defs.Gap.Vertex
import SigmaModel.Proofs.Ends.ChordSearch.TorusExpSum

/-! Geometry of the vertex rectangles for TiltRectangleMoments, P2:L5305–5309,L5316–5319. -/

public section

namespace SigmaModel.TiltRectangleMoments

open Compact Cal Tilt CostTuples

private theorem corner_coord_dist_le {R K : ℕ} [NeZero R] [NeZero (R / K)] (hR : R = K * (R / K))
    (x y : ZMod (R / K)) :
    (((K * x.val : ℕ) : ZMod R) - ((K * y.val : ℕ) : ZMod R)).valMinAbs.natAbs ≤
      K * (x - y).valMinAbs.natAbs := by
  let u := (x - y).valMinAbs
  have hu : ((((x.val : ℤ) - (y.val : ℤ)) : ℤ) : ZMod (R / K)) = (u : ZMod (R / K)) := by
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, show (u : ZMod (R / K)) = x - y from ZMod.coe_valMinAbs _]
  obtain ⟨z, hz⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hu
  have he :
      (((K : ℤ) * u : ℤ) : ZMod R) =
        (((K * x.val : ℕ) : ZMod R) - ((K * y.val : ℕ) : ZMod R)) := by
    suffices hcast : ((K * u : ℤ) : ZMod R) =
        (((K : ℤ) * x.val - (K : ℤ) * y.val : ℤ) : ZMod R) by
      push_cast at hcast ⊢
      exact hcast
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
    refine ⟨-z, ?_⟩
    conv_rhs => rw [hR, Nat.cast_mul]
    linear_combination -(K : ℤ) * hz
  refine (ZMod.natAbs_min_of_le_div_two R _ ((K : ℤ) * u)
    ((ZMod.coe_valMinAbs _).trans he.symm) (ZMod.natAbs_valMinAbs_le _)).trans_eq ?_
  rw [Int.natAbs_mul, Int.natAbs_natCast]

theorem spinSite_dist_le {R K : ℕ} [NeZero R] [NeZero (R / K)] (hKR : K ∣ R)
    (x y : Site (R / K) (R / K)) :
    siteDist (spinSite R K x) (spinSite R K y) ≤ K * siteDist x y := by
  have hR : R = K * (R / K) := (Nat.mul_div_cancel' hKR).symm
  simp only [spinSite, terminalStart, Nat.mod_eq_zero_of_dvd hKR, ite_self, add_zero,
    siteDist, Nat.mul_add]
  exact Nat.add_le_add (corner_coord_dist_le hR _ _) (corner_coord_dist_le hR _ _)

private theorem mesh_dvd (s : Schedule) (i : Fin (s.J + 1)) :
    s.mesh ∣ s.sideAt true i := by
  change s.mesh ∣ s.mesh * _ * _
  exact (dvd_mul_right _ _).trans (dvd_mul_right _ _)

noncomputable def cornerParent (s : Schedule) (i : Fin (s.J + 1))
    (z : Site (s.sideAt true i / s.mesh) (s.sideAt true i / s.mesh)) :
    s.LevelSite true (Fin.last s.J) :=
  Cal.ancestor s true i (Fin.last s.J) (spinSite (s.sideAt true i) s.mesh z)

theorem cornerParent_dist_le {s : Schedule} (hs : s.Valid) (i : Fin (s.J + 1))
    [NeZero (s.sideAt true i / s.mesh)] (x y : _) :
    siteDist (cornerParent s i x) (cornerParent s i y) ≤ s.mesh * siteDist x y := by
  have := s.levelNeZero hs true i
  exact (CalEntropyJoint.siteDist_ancestor_le hs (Fin.le_last i) _ _).trans
    (spinSite_dist_le (mesh_dvd s i) x y)

theorem spinSite_injective {R K : ℕ} [NeZero (R / K)] (hK : 0 < K) (hKR : K ∣ R) :
    Function.Injective (spinSite R K) := by
  have hR : R = K * (R / K) := (Nat.mul_div_cancel' hKR).symm
  have : NeZero R := ⟨by rw [hR]; exact Nat.mul_ne_zero hK.ne' (NeZero.ne _)⟩
  have hcoord (x y : ZMod (R / K))
      (h : ((K * x.val : ℕ) : ZMod R) = ((K * y.val : ℕ) : ZMod R)) : x = y := by
    have hh (z : ZMod (R / K)) : K * z.val < R := by
      exact (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt z) hK).trans_eq hR.symm
    apply ZMod.val_injective _
    simpa only [ZMod.val_natCast_of_lt (hh x), ZMod.val_natCast_of_lt (hh y)] using
      Nat.eq_of_mul_eq_mul_left hK (by
        simpa only [ZMod.val_natCast_of_lt (hh x), ZMod.val_natCast_of_lt (hh y)] using
          congrArg ZMod.val h)
  intro x y he
  simp only [spinSite, terminalStart, Nat.mod_eq_zero_of_dvd hKR, ite_self, add_zero,
    Prod.ext_iff] at he
  exact Prod.ext (hcoord _ _ he.1) (hcoord _ _ he.2)

theorem collar_eight_le {b : ℕ} (hb : 100 ≤ b) : 8 * collar b ≤ b := by
  unfold collar
  have hb' : (100 : ℝ) ≤ b := by exact_mod_cast hb
  have hs := Real.sq_sqrt (by positivity : 0 ≤ (b : ℝ))
  have h10 : (10 : ℝ) ≤ Real.sqrt b := by nlinarith [Real.sqrt_nonneg (b : ℝ)]
  have hc := Nat.ceil_lt_add_one (Real.sqrt_nonneg (b : ℝ))
  have : 8 * (↑⌈Real.sqrt (b : ℝ)⌉₊ : ℝ) ≤ (b : ℝ) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h10) (show 0 ≤ Real.sqrt b + 2 by positivity)]
  exact_mod_cast this

theorem sqrt_le_collar (b : ℕ) : Real.sqrt b ≤ (collar b : ℝ) :=
  Nat.le_ceil _

noncomputable def trimOrigin {R h b : ℕ} (o : Site R R) (i : Tile h b) (t : ℕ) :
    Site R R :=
  o + (((b * i.1.val + t * collar b : ℕ) : ZMod R),
    ((b * i.2.val + t * collar b : ℕ) : ZMod R))

theorem trimmed_eq_square {R h b : ℕ} (o : Site R R) (i : Tile h b) (t : ℕ) :
    trimmed o i t = square (trimOrigin o i t) (b - 2 * t * collar b) := by rw [trimmed, trimOrigin]

theorem trimmed_card {R h b : ℕ} (o : Site R R) (i : Tile h b) (t : ℕ) (hb : b ≤ R) :
    (trimmed o i t).card = (b - 2 * t * collar b) ^ 2 :=
  square_card _ ((Nat.sub_le _ _).trans hb)

private theorem coord_separated {R h b c q q' a a' : ℕ} (o : ZMod R)
    (hR : 2 * h ≤ R) (hq' : q' < h / b) (hqq : q < q')
    (ha : a < b - 2 * c) (ha' : a' < b - 2 * c) :
    2 * c ≤ ((o + (b * q + c + a : ℕ)) - (o + (b * q' + c + a' : ℕ))).valMinAbs.natAbs := by
  let l := b * q + c + a
  let r := b * q' + c + a'
  have h₁ := Nat.mul_le_mul_left b (show q + 1 ≤ q' by omega)
  have h₂ := (Nat.mul_le_mul_left b (show q' + 1 ≤ h / b by omega)).trans (Nat.mul_div_le h b)
  rw [Nat.mul_add, mul_one] at h₁ h₂
  have hlr : l ≤ r := by dsimp [l, r]; omega
  have hhalf : r - l ≤ R / 2 := by dsimp [l, r]; omega
  change 2 * c ≤ ((o + (l : ZMod R)) - (o + (r : ZMod R))).valMinAbs.natAbs
  have he : (o + (l : ZMod R)) - (o + (r : ZMod R)) = -((r - l : ℕ) : ZMod R) := by
    rw [Nat.cast_sub hlr]
    abel
  rw [he, ZMod.natAbs_valMinAbs_neg, ZMod.valMinAbs_natCast_of_le_half hhalf, Int.natAbs_natCast]
  dsimp [l, r]
  omega

private theorem coord_separated_of_ne {R h b c q q' a a' : ℕ} (o : ZMod R)
    (hR : 2 * h ≤ R) (hq : q < h / b) (hq' : q' < h / b) (hqq : q ≠ q')
    (ha : a < b - 2 * c) (ha' : a' < b - 2 * c) :
    2 * c ≤ ((o + (b * q + c + a : ℕ)) - (o + (b * q' + c + a' : ℕ))).valMinAbs.natAbs := by
  rcases lt_or_gt_of_ne hqq with ht | ht
  · exact coord_separated o hR hq' ht ha ha'
  · rw [← ZMod.natAbs_valMinAbs_neg, neg_sub]
    exact coord_separated o hR hq ht ha' ha

theorem trimmed_dist {R h b t : ℕ} (o : Site R R) {i i' : Tile h b}
    (hR : 2 * h ≤ R) (hi : i ≠ i') {x y : Site R R}
    (hx : x ∈ trimmed o i t) (hy : y ∈ trimmed o i' t) : 2 * t * collar b ≤ siteDist x y := by
  rw [trimmed_eq_square] at hx hy
  obtain ⟨a, ha, c, hc, rfl⟩ := mem_square_coords.mp hx
  obtain ⟨a', ha', c', hc', rfl⟩ := mem_square_coords.mp hy
  rw [mul_assoc] at ha hc ha' hc' ⊢
  simp only [squareCorner, trimOrigin, Prod.fst_add, Prod.snd_add, siteDist, add_assoc,
    ← Nat.cast_add]
  simp only [← Nat.add_assoc]
  by_cases h : i.1 = i'.1
  · exact (coord_separated_of_ne o.2 hR i.2.isLt i'.2.isLt
      (fun he => hi (Prod.ext h (Fin.ext he))) hc hc').trans (Nat.le_add_left _ _)
  · exact (coord_separated_of_ne o.1 hR i.1.isLt i'.1.isLt (h ∘ Fin.ext) ha ha').trans
      (Nat.le_add_right _ _)

theorem card_parent_preimage_le {s : Schedule} (hs : s.Valid) (hi : Fin (s.J + 1))
    [NeZero (s.sideAt true hi / s.mesh)] (hK : 0 < s.mesh)
    (A : Finset (s.LevelSite true (Fin.last s.J))) :
    (Finset.univ.filter fun x => cornerParent s hi x ∈ A).card ≤
      A.card * (s.L ^ Cal.depth hi) ^ 2 := by
  classical
  let F := Finset.univ.filter fun x => cornerParent s hi x ∈ A
  let f := spinSite (s.sideAt true hi) s.mesh
  have inj : Function.Injective f := spinSite_injective hK (mesh_dvd s hi)
  rw [← Finset.card_image_of_injective F inj]
  have hsub : F.image f ⊆ A.biUnion (fun x => descendants s hs true hi (Fin.last s.J) {x}) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    refine Finset.mem_biUnion.mpr ⟨cornerParent s hi y, (Finset.mem_filter.mp hy).2, ?_⟩
    simp [descendants, cornerParent, f]
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  simp_rw [CalTestsLimit.card_block (hs := hs) (Fin.le_last hi)]
  simp [Cal.depth, Fin.val_last]

theorem vertexRectangle_dist {s : Schedule} (hs : s.Valid) (k : Fin (s.J + 1))
    [NeZero (s.sideAt true k / s.mesh)] {h b : ℕ} (o : s.LevelSite true (Fin.last s.J))
    (hR : 2 * h ≤ s.sideAt true s.J) {i i' : Tile h b} (hi : i ≠ i') {x y : _}
    (hx : x ∈ vertexRectangle hs k o i) (hy : y ∈ vertexRectangle hs k o i') :
    2 * collar b ≤ s.mesh * siteDist x y := by
  have hx' : cornerParent s k x ∈ trimmed o i 1 := (Finset.mem_filter.mp hx).2
  have hy' : cornerParent s k y ∈ trimmed o i' 1 := (Finset.mem_filter.mp hy).2
  simpa using (trimmed_dist o hR hi hx' hy').trans (cornerParent_dist_le hs k x y)

theorem inner_square_dist {R n d : ℕ} (o : Site R R) {x y : Site R R}
    (hx : x ∈ square (o + ((d : ZMod R), (d : ZMod R))) (n - 2 * d))
    (hy : y ∉ square o n) : d ≤ siteDist x y := by
  obtain ⟨a, ha, c, hc, rfl⟩ := mem_square_coords.mp hx
  have he : ∀ u < n, ∀ v < n, y ≠ squareCorner o u v :=
    fun u hu v hv he => hy (mem_square_coords.mpr ⟨u, hu, v, hv, he⟩)
  have h1 : (squareCorner (o + ((d : ZMod R), (d : ZMod R))) a c).1 =
      o.1 + (d + a : ℕ) := by simp [squareCorner, add_assoc]
  have h2 : (squareCorner (o + ((d : ZMod R), (d : ZMod R))) a c).2 =
      o.2 + (d + c : ℕ) := by simp [squareCorner, add_assoc]
  unfold siteDist
  rw [h1, h2]
  by_cases ex : ∃ u < n, y.1 = o.1 + (u : ZMod R)
  · obtain ⟨u, hu, eu⟩ := ex
    have ey : ∀ v < n, y.2 ≠ o.2 + (v : ZMod R) :=
      fun v hv ev => he u hu v hv (Prod.ext eu ev)
    exact (GapPieceInteraction.intervalDepth_le o.2 y.2 (i := d + c) (d := d)
      (by omega) (by omega) (fun v hv h => ey v hv h)).trans (Nat.le_add_left _ _)
  · exact (GapPieceInteraction.intervalDepth_le o.1 y.1 (i := d + a) (d := d)
      (by omega) (by omega) (fun u hu h => ex ⟨u, hu, h⟩)).trans (Nat.le_add_right _ _)

private theorem inner_form {R h b : ℕ} (o : Site R R) (i : Tile h b) :
    trimmed o i 2 =
      square (trimOrigin o i 1 + ((collar b : ZMod R), (collar b : ZMod R)))
        ((b - 2 * collar b) - 2 * collar b) := by
  rw [trimmed_eq_square]
  have hlen : b - 2 * 2 * collar b = b - 2 * collar b - 2 * collar b := by omega
  rw [hlen]
  congr 1
  unfold trimOrigin
  rw [add_assoc]
  congr 1
  ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> push_cast <;> ring

theorem trimmed_inner_dist {R h b : ℕ} (o : Site R R) (i : Tile h b) {x y : Site R R}
    (hx : x ∈ trimmed o i 2) (hy : y ∉ trimmed o i 1) : collar b ≤ siteDist x y :=
  inner_square_dist _ (inner_form o i ▸ hx) ((trimmed_eq_square o i 1) ▸ hy)

private theorem trimmed_inner_subset {R h b : ℕ} (o : Site R R) (i : Tile h b) :
    trimmed o i 2 ⊆ trimmed o i 1 := by
  rw [inner_form, trimmed_eq_square]
  intro x hx
  obtain ⟨a, ha, c, hc, rfl⟩ := mem_square_coords.mp hx
  simp only [mul_one] at ha hc ⊢
  refine mem_square_coords.mpr ⟨collar b + a, by omega, collar b + c, by omega, ?_⟩
  simp [squareCorner, add_assoc]

theorem trimmed_rim_card_le {R h b : ℕ} (o : Site R R) (i : Tile h b) (hb : b ≤ R) :
    (trimmed o i 1 \ trimmed o i 2).card ≤ 4 * b * collar b := by
  have he := Finset.card_sdiff_of_subset (trimmed_inner_subset o i)
  rw [he, trimmed_card o i 1 hb, trimmed_card o i 2 hb]
  simp only [mul_one]
  let n := b - 2 * collar b
  let m := b - 4 * collar b
  have h : n ≤ m + 2 * collar b := by dsimp [n, m]; omega
  have hm : m ≤ n := by dsimp [n, m]; omega
  have hn : n ≤ b := Nat.sub_le _ _
  have e : n ^ 2 = m ^ 2 + (n - m) * (n + m) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm
    rw [hk, Nat.add_sub_cancel_left]
    ring
  change n ^ 2 - m ^ 2 ≤ _
  rw [e, Nat.add_sub_cancel_left]
  refine (Nat.mul_le_mul (show n - m ≤ 2 * collar b by omega)
    (show n + m ≤ 2 * b by omega)).trans_eq ?_
  ring

open Gap

private theorem exp_row_bound {R : ℕ} [NeZero R] {a c d : ℝ}
    (ha : 0 < a) (ha₁ : a < 1) (hac : 2 * a ≤ c)
    (x : Site R R) (S : Finset (Site R R)) (hd : ∀ z ∈ S, d ≤ (siteDist x z : ℝ)) :
    ∑ z ∈ S, Real.exp (-c * siteDist x z) ≤ Real.exp (-a * d) * (4 / a) ^ 2 := by
  calc
    _ ≤ ∑ z ∈ S, Real.exp (-a * d) * Real.exp (-a * siteDist x z) := by
      refine Finset.sum_le_sum fun z hz => ?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by
        nlinarith [mul_le_mul_of_nonneg_left (hd z hz) ha.le,
          mul_le_mul_of_nonneg_right hac (Nat.cast_nonneg (α := ℝ) (siteDist x z))])
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        (fun _ _ _ => (Real.exp_pos _).le)).trans
          (CompactBondWeightSum.sum_exp_siteDist_le ha ha₁ x)

variable {s : Schedule} (hs : s.Valid) (k : Fin (s.J + 1))
  [NeZero (s.sideAt true k / s.mesh)] {h b : ℕ} (o : s.LevelSite true (Fin.last s.J))

theorem vertexRectangle_disjoint (hb : 0 < b) (hR : 2 * h ≤ s.sideAt true s.J)
    {i i' : Tile h b} (hi : i ≠ i') :
    Disjoint (vertexRectangle hs k o i) (vertexRectangle hs k o i') := by
  refine Finset.disjoint_left.mpr fun x hx hx' => ?_
  have hc : 0 < collar b := by
    have h := (Real.sqrt_pos.mpr (by exact_mod_cast hb)).trans_le (sqrt_le_collar b)
    exact_mod_cast h
  have hd := vertexRectangle_dist hs k o hR hi hx hx'
  simp only [siteDist, sub_self, ZMod.valMinAbs_zero, Int.natAbs_zero, add_zero, mul_zero] at hd
  omega

private theorem cast_dist_ge {d K t : ℕ} (hK : 0 < K) (hd : d ≤ K * t) :
    (d : ℝ) / K ≤ (t : ℝ) :=
  (div_le_iff₀ (by exact_mod_cast hK)).mpr (by exact_mod_cast (mul_comm K t ▸ hd))

theorem rectangle_other_cost (hK : 0 < s.mesh) (hb : b ≤ h)
    (hR : 2 * h ≤ s.sideAt true s.J) (i : Tile h b) {C c a : ℝ}
    (hC : 0 ≤ C) (ha : 0 < a) (ha₁ : a < 1) (hac : 2 * a ≤ c) :
    let R := fun i : Tile h b => vertexRectangle hs k o i
    interaction C c (R i) ((Finset.univ.biUnion R) \ R i) ≤
      C * ((s.L ^ Cal.depth k : ℕ) : ℝ) ^ 2 * (b : ℝ) ^ 2 *
        (Real.exp (-a * ((collar b : ℝ) / s.mesh)) * (4 / a) ^ 2) := by
  classical
  intro R
  have hcard : (R i).card ≤ (s.L ^ Cal.depth k)^2 * b^2 := by
    have ht := card_parent_preimage_le hs k hK (trimmed o i 1)
    change (R i).card ≤ _ at ht
    have hbR : b ≤ s.sideAt true (Fin.last s.J) := by
      change b ≤ s.sideAt true s.J
      omega
    rw [trimmed_card o i 1 hbR, mul_comm] at ht
    exact ht.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ _) _))
  unfold interaction
  calc
    _ ≤ C * ((R i).card * (Real.exp (-a * ((collar b : ℝ) / s.mesh)) * (4 / a) ^ 2)) := by
      refine mul_le_mul_of_nonneg_left ?_ hC
      rw [← nsmul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ fun x hx => exp_row_bound ha ha₁ hac x _ ?_
      intro y hy
      obtain ⟨hy, hny⟩ := Finset.mem_sdiff.mp hy
      obtain ⟨i', -, hy'⟩ := Finset.mem_biUnion.mp hy
      have hne : i ≠ i' := fun e => hny (e ▸ hy')
      exact cast_dist_ge hK ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
        (vertexRectangle_dist hs k o hR hne hx hy'))
    _ ≤ _ := by
      have hcast : ((R i).card : ℝ) ≤ ((s.L ^ Cal.depth k : ℕ) : ℝ) ^ 2 * (b : ℝ) ^ 2 := by
        exact_mod_cast hcard
      calc
        _ ≤ C * ((((s.L ^ Cal.depth k : ℕ) : ℝ) ^ 2 * (b : ℝ) ^ 2) *
            (Real.exp (-a * ((collar b : ℝ) / s.mesh)) * (4 / a) ^ 2)) := by gcongr
        _ = _ := by ring

theorem rectangle_exterior_cost (hK : 0 < s.mesh) (hb : b ≤ s.sideAt true s.J)
    (i : Tile h b) {C c a : ℝ} (hC : 0 ≤ C) (ha : 0 < a) (ha₁ : a < 1) (hac : 2 * a ≤ c) :
    let R := vertexRectangle hs k o i
    interaction C c R (Finset.univ \ R) ≤
      C * ((s.L ^ Cal.depth k : ℕ) : ℝ) ^ 2 * (4 / a) ^ 2 *
        (4 * b * collar b + (b : ℝ) ^ 2 * Real.exp (-a * ((collar b : ℝ) / s.mesh))) := by
  classical
  intro R
  let T := Finset.univ \ R
  let f := fun x => ∑ y ∈ T, Real.exp (-c * siteDist x y)
  let U := R.filter fun x => cornerParent s k x ∈ trimmed o i 2
  have hU : U ⊆ R := Finset.filter_subset _ _
  have hUcard : U.card ≤ (s.L ^ Cal.depth k)^2 * b^2 := by
    refine (Finset.card_le_card (t := Finset.univ.filter
      fun x => cornerParent s k x ∈ trimmed o i 2) ?_).trans ?_
    · intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
    · refine (card_parent_preimage_le hs k hK _).trans ?_
      rw [trimmed_card o i 2 hb, mul_comm]
      gcongr
      omega
  have hRim : (R \ U).card ≤ (s.L ^ Cal.depth k)^2 * (4 * b * collar b) := by
    refine (Finset.card_le_card (t := Finset.univ.filter
      fun x => cornerParent s k x ∈ trimmed o i 1 \ trimmed o i 2) ?_).trans ?_
    · intro x hx
      obtain ⟨hx, hnx⟩ := Finset.mem_sdiff.mp hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr
        ⟨(Finset.mem_filter.mp hx).2, fun hi => hnx (Finset.mem_filter.mpr ⟨hx, hi⟩)⟩⟩
    · refine (card_parent_preimage_le hs k hK _).trans ?_
      rw [mul_comm]
      gcongr
      exact trimmed_rim_card_le o i hb
  have hinner : ∑ x ∈ U, f x ≤ U.card *
      (Real.exp (-a * ((collar b : ℝ) / s.mesh)) * (4 / a) ^ 2) := by
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun x hx => exp_row_bound ha ha₁ hac x _ ?_
    intro y hy
    exact cast_dist_ge hK ((trimmed_inner_dist o i (Finset.mem_filter.mp hx).2
      (fun hy' => (Finset.mem_sdiff.mp hy).2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy'⟩))).trans
      (cornerParent_dist_le hs k x y))
  have houter : ∑ x ∈ R \ U, f x ≤ (R \ U).card * (4 / a) ^ 2 := by
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun x _ => ?_
    simpa [f] using exp_row_bound (d := 0) ha ha₁ hac x T (fun _ _ => by positivity)
  have he := Finset.sum_sdiff hU (f := f)
  have hUcast : (U.card : ℝ) ≤ ((s.L ^ Cal.depth k : ℕ) : ℝ) ^ 2 * (b : ℝ) ^ 2 := by
    exact_mod_cast hUcard
  have hRcast : ((R \ U).card : ℝ) ≤ ((s.L ^ Cal.depth k : ℕ) : ℝ) ^ 2 *
      (4 * b * collar b) := by exact_mod_cast hRim
  change C * (∑ x ∈ R, f x) ≤ _
  rw [← he]
  calc
    _ ≤ C * (((s.L ^ Cal.depth k : ℕ) : ℝ) ^ 2 * (4 * b * collar b) * (4 / a) ^ 2 +
        ((s.L ^ Cal.depth k : ℕ) : ℝ) ^ 2 * (b : ℝ) ^ 2 *
          (Real.exp (-a * ((collar b : ℝ) / s.mesh)) * (4 / a) ^ 2)) := by
      refine mul_le_mul_of_nonneg_left (add_le_add (houter.trans ?_) (hinner.trans ?_)) hC
      · exact mul_le_mul_of_nonneg_right hRcast (sq_nonneg _)
      · exact mul_le_mul_of_nonneg_right hUcast (by positivity)
    _ = _ := by ring

end SigmaModel.TiltRectangleMoments
