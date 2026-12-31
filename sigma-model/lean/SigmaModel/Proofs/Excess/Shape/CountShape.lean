module

public import SigmaModel.Statements.Excess.Limits
import Mathlib.Analysis.Convex.Slope

/-! Proof of `CountShape.Stmt`, Paper 1 L7132–L7137. -/

public section

open Filter Set
open scoped Topology

namespace SigmaModel

private lemma tendsto_sInf_image_Ioi {a : ℝ} {f : ℝ → ℝ}
    (hf : AntitoneOn f (Ioi a)) (hb : BddBelow (f '' Ioi a)) :
    Tendsto f atTop (𝓝 (sInf (f '' Ioi a))) := by
  have hne : (f '' Ioi a).Nonempty := (nonempty_Ioi (a := a)).image f
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb'
    filter_upwards [eventually_gt_atTop a] with x hx
    exact hb'.trans_le (csInf_le hb ⟨x, hx, rfl⟩)
  · intro b hb'
    obtain ⟨_, ⟨x, hx, rfl⟩, hxb⟩ := exists_lt_of_csInf_lt hne hb'
    filter_upwards [eventually_ge_atTop x] with y hxy
    exact (hf hx (lt_of_lt_of_le hx hxy) hxy).trans_lt hxb

private lemma convex_chord_le_rate {a : ℝ} {f : ℝ → ℝ} {L : ℝ}
    (ha : 0 < a) (hf : ConvexOn ℝ (Ioi a) f)
    (hlim : Tendsto (fun z => f z / z) atTop (𝓝 L))
    {x y : ℝ} (hx : a < x) (hxy : x < y) :
    f y - f x ≤ (y - x) * L := by
  let d := (f y - f x) / (y - x)
  have hvanish (c : ℝ) : Tendsto (fun z : ℝ => c / z) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul c
  have hleft : Tendsto (fun z => d * (1 - y / z)) atTop (𝓝 d) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hvanish y) |>.const_mul d
  have hright : Tendsto (fun z => f z / z - f y / z) atTop (𝓝 L) := by
    simpa using hlim.sub (hvanish (f y))
  have hd : d ≤ L := by
    apply le_of_tendsto_of_tendsto hleft hright
    filter_upwards [eventually_gt_atTop y] with z hz
    have hz0 : 0 < z := ha.trans (hx.trans (hxy.trans hz))
    have hchord : d * (z - y) ≤ f z - f y :=
      (le_div_iff₀ (sub_pos.mpr hz)).mp
        (hf.slope_mono_adjacent hx (hx.trans (hxy.trans hz)) hxy hz)
    calc
      d * (1 - y / z) = d * (z - y) / z := by field_simp
      _ ≤ (f z - f y) / z := div_le_div_of_nonneg_right hchord hz0.le
      _ = f z / z - f y / z := sub_div _ _ _
  simpa only [mul_comm L (y - x)] using (div_le_iff₀ (sub_pos.mpr hxy)).mp hd

private lemma area_ratios_nonempty (s₀ : ℝ) (G : ℝ → ℝ → ℝ) :
    {v | ∃ X > s₀, ∃ Y > s₀, v = G X Y / (X * Y)}.Nonempty := by
  have h : s₀ < s₀ + 1 := lt_add_one s₀
  exact ⟨_, s₀ + 1, h, s₀ + 1, h, rfl⟩

private lemma area_bounds {U : Filter ℝ} {h : ℝ → ℕ} {g : ℝ → ℝ → ℕ → ℝ}
    {s₀ C : ℝ} {G : ℝ → ℝ → ℝ} (hs : 0 < s₀) (hG : CountLimit U h g s₀ C G) :
    0 ≤ countArea s₀ G ∧ ∀ X > s₀, ∀ Y > s₀, countArea s₀ G ≤ G X Y / (X * Y) := by
  let ratios := {v | ∃ X > s₀, ∃ Y > s₀, v = G X Y / (X * Y)}
  have hnonneg : ∀ v ∈ ratios, 0 ≤ v := by
    rintro _ ⟨X, hX, Y, hY, rfl⟩
    exact div_nonneg (hG.1 X hX Y hY).2.2.1 (mul_nonneg (hs.trans hX).le (hs.trans hY).le)
  exact ⟨le_csInf (area_ratios_nonempty s₀ G) hnonneg,
    fun X hX Y hY => csInf_le ⟨0, hnonneg⟩ ⟨X, hX, Y, hY, rfl⟩⟩

private lemma residual_rate_eq (G : ℝ → ℝ → ℝ) (s₀ X Y : ℝ)
    (hX : 0 < X) (hY : 0 < Y) :
    countResidual s₀ G X Y / X = (G X Y / (X * Y) - countArea s₀ G) * Y := by
  unfold countResidual
  field_simp

private lemma residual_rate_bounds {U : Filter ℝ} {h : ℝ → ℕ} {g : ℝ → ℝ → ℕ → ℝ}
    {s₀ C : ℝ} {G : ℝ → ℝ → ℝ} (hs : 0 < s₀) (hG : CountLimit U h g s₀ C G)
    {X Y : ℝ} (hX : s₀ < X) (hY : s₀ < Y) :
    0 ≤ countResidual s₀ G X Y / X ∧ countResidual s₀ G X Y / X ≤ C * Y := by
  obtain ⟨hA, hAratio⟩ := area_bounds hs hG
  have hX0 := hs.trans hX
  have hY0 := hs.trans hY
  refine ⟨?_, ?_⟩
  · rw [residual_rate_eq G s₀ X Y hX0 hY0]
    exact mul_nonneg (sub_nonneg.mpr (hAratio X hX Y hY)) hY0.le
  · have harea : 0 ≤ countArea s₀ G * X * Y :=
      mul_nonneg (mul_nonneg hA hX0.le) hY0.le
    have hbound := (hG.1 X hX Y hY).2.2.2
    apply (div_le_iff₀ hX0).mpr
    unfold countResidual
    calc
      G X Y - countArea s₀ G * X * Y ≤ G X Y := sub_le_self _ harea
      _ ≤ C * X * Y := hbound
      _ = C * Y * X := by ring

private lemma slope_properties {U : Filter ℝ} {h : ℝ → ℕ} {g : ℝ → ℝ → ℕ → ℝ}
    {s₀ C : ℝ} {G : ℝ → ℝ → ℝ} (hs : 0 < s₀) (hG : CountLimit U h g s₀ C G)
    {Y : ℝ} (hY : s₀ < Y) :
    0 ≤ countSlope s₀ G Y ∧ countSlope s₀ G Y ≤ C * Y ∧
    Tendsto (fun X => countResidual s₀ G X Y / X) atTop (𝓝 (countSlope s₀ G Y)) ∧
    ∀ X > s₀, countSlope s₀ G Y ≤ countResidual s₀ G X Y / X := by
  let f := fun X => countResidual s₀ G X Y / X
  have hY0 := hs.trans hY
  have hanti : AntitoneOn f (Ioi s₀) := by
    intro X hX Z hZ hXZ
    change countResidual s₀ G Z Y / Z ≤ countResidual s₀ G X Y / X
    rw [residual_rate_eq G s₀ Z Y (hs.trans hZ) hY0,
      residual_rate_eq G s₀ X Y (hs.trans hX) hY0]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_right ((hG.2 Y hY).2 hX hZ hXZ) _) hY0.le
  have hnonneg : ∀ v ∈ f '' Ioi s₀, 0 ≤ v := by
    rintro _ ⟨X, hX, rfl⟩
    exact (residual_rate_bounds hs hG hX hY).1
  have hbdd : BddBelow (f '' Ioi s₀) := ⟨0, hnonneg⟩
  have hu X (hX : s₀ < X) : countSlope s₀ G Y ≤ f X :=
    csInf_le hbdd ⟨X, hX, rfl⟩
  have hsample : s₀ < s₀ + 1 := lt_add_one s₀
  exact ⟨le_csInf (nonempty_Ioi.image f) hnonneg,
    (hu _ hsample).trans (residual_rate_bounds hs hG hsample hY).2,
    tendsto_sInf_image_Ioi hanti hbdd, hu⟩

private lemma slope_sublinear {U : Filter ℝ} {h : ℝ → ℕ} {g : ℝ → ℝ → ℕ → ℝ}
    {s₀ C : ℝ} {G : ℝ → ℝ → ℝ} (hs : 0 < s₀) (hG : CountLimit U h g s₀ C G) :
    Tendsto (fun Y => countSlope s₀ G Y / Y) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    filter_upwards [eventually_gt_atTop s₀] with Y hY
    exact hb.trans_le (div_nonneg (slope_properties hs hG hY).1 (hs.trans hY).le)
  · intro b hb
    have hab : countArea s₀ G < countArea s₀ G + b := lt_add_of_pos_right _ hb
    obtain ⟨_, ⟨X, hX, Y₀, hY₀, rfl⟩, hnear⟩ :=
      exists_lt_of_csInf_lt (area_ratios_nonempty s₀ G) hab
    filter_upwards [eventually_ge_atTop Y₀] with Y hlarge
    have hY := hY₀.trans_le hlarge
    have hY0 := hs.trans hY
    have hratio : G X Y / (X * Y) ≤ G X Y₀ / (X * Y₀) := by
      rw [(hG.1 X hX Y hY).2.1, (hG.1 X hX Y₀ hY₀).2.1, mul_comm X Y, mul_comm X Y₀]
      exact (hG.2 X hX).2 hY₀ hY hlarge
    have hbound := div_le_div_of_nonneg_right ((slope_properties hs hG hY).2.2.2 X hX) hY0.le
    rw [residual_rate_eq G s₀ X Y (hs.trans hX) hY0, mul_div_cancel_right₀ _ hY0.ne'] at hbound
    linarith

private lemma residual_convex {U : Filter ℝ} {h : ℝ → ℕ} {g : ℝ → ℝ → ℕ → ℝ}
    {s₀ C : ℝ} {G : ℝ → ℝ → ℝ} (hs : 0 < s₀) (hG : CountLimit U h g s₀ C G)
    {Y : ℝ} (hY : s₀ < Y) :
    ConvexOn ℝ (Ioi s₀) (fun X => countResidual s₀ G X Y) := by
  have hA := (area_bounds hs hG).1
  have haffine := (concaveOn_id (convex_Ioi s₀)).smul (mul_nonneg hA (hs.trans hY).le)
  apply ((hG.2 Y hY).1.sub haffine).congr
  intro X _
  change G X Y - (countArea s₀ G * Y) * X = countResidual s₀ G X Y
  unfold countResidual
  ring

private lemma slope_convex {U : Filter ℝ} {h : ℝ → ℕ} {g : ℝ → ℝ → ℕ → ℝ}
    {s₀ C : ℝ} {G : ℝ → ℝ → ℝ} (hs : 0 < s₀) (hG : CountLimit U h g s₀ C G) :
    ConvexOn ℝ (Ioi s₀) (countSlope s₀ G) := by
  have hconv := convex_Ioi (𝕜 := ℝ) s₀
  have hrate (X : ℝ) (hX : s₀ < X) :
      ConvexOn ℝ (Ioi s₀) (fun Y => countResidual s₀ G X Y / X) := by
    apply ((residual_convex hs hG hX).smul (inv_nonneg.mpr (hs.trans hX).le)).congr
    intro Y hY
    change X⁻¹ * countResidual s₀ G Y X = countResidual s₀ G X Y / X
    unfold countResidual
    rw [(hG.1 Y hY X hX).2.1]
    simp only [div_eq_mul_inv]
    ring
  refine ⟨hconv, ?_⟩
  intro Y hY Z hZ a b ha hb hab
  have hW := hconv hY hZ ha hb hab
  have hlim {W : ℝ} (hW : W ∈ Ioi s₀) :
      Tendsto (fun X => countResidual s₀ G X W / X) atTop (𝓝 (countSlope s₀ G W)) :=
    (slope_properties hs hG hW).2.2.1
  change countSlope s₀ G (a • Y + b • Z) ≤ a * countSlope s₀ G Y + b * countSlope s₀ G Z
  apply le_of_tendsto_of_tendsto (hlim hW) (((hlim hY).const_mul a).add ((hlim hZ).const_mul b))
  filter_upwards [eventually_gt_atTop s₀] with X hX
  exact (hrate X hX).2 hY hZ ha hb hab

/-- The area and slope infima give the shape of every limit on the open quadrant. -/
theorem CountShape.proof : CountShape.Stmt := by
  intro U h g s₀ C G hs hG
  have hconv := slope_convex hs hG
  have hsub := slope_sublinear hs hG
  refine ⟨(area_bounds hs hG).1, hconv, ?_, hsub, ?_⟩
  · intro Y hY Z _ hYZ
    rcases eq_or_lt_of_le hYZ with rfl | hlt
    · rfl
    · have hchord := convex_chord_le_rate hs hconv hsub hY hlt
      linarith
  · intro Y hY
    obtain ⟨hpos, hub, hlim, hlow⟩ := slope_properties hs hG hY
    refine ⟨hpos, hub, hlim, ?_, ?_⟩
    · intro X hX Z _ hXZ
      rcases eq_or_lt_of_le hXZ with rfl | hlt
      · rfl
      · have hchord := convex_chord_le_rate hs (residual_convex hs hG hY) hlim hX hlt
        unfold countRemainder
        linarith
    · intro X hX
      have hbound := (le_div_iff₀ (hs.trans hX)).mp (hlow X hX)
      unfold countRemainder
      linarith

end SigmaModel
