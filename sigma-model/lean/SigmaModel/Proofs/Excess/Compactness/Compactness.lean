module

public import SigmaModel.Proofs.Excess.Compactness.ScaledMesh

/-! Ultrafilter compactness of the scaled excess, `CountCompactness`, from L7125–L7130. -/

public section

open Filter Set
open scoped Topology

namespace SigmaModel
namespace CountCompactness

private noncomputable def meshWidth (h : ℕ) (y : ℝ) : ℕ := ⌈y * (h : ℝ)⌉₊

private noncomputable def sample (h : ℝ → ℕ) (g : ℝ → ℝ → ℕ → ℝ) (x y β : ℝ) : ℝ :=
  g β (x * h β) (meshWidth (h β) y)

private theorem eventually_large_mesh {F : Filter ℝ} {h : ℝ → ℕ} {s : ℝ}
    (hh : Tendsto h F atTop) (hs : 0 < s) :
    ∀ᶠ β in F, 0 < (h β : ℝ) ∧ 3 ≤ s * h β := by
  have hcast : Tendsto (fun β => (h β : ℝ)) F atTop := tendsto_natCast_atTop_atTop.comp hh
  filter_upwards [tendsto_atTop.mp hcast (3 / s + 1)] with β hβ
  refine ⟨(by positivity : 0 < 3 / s + 1).trans_le hβ, ?_⟩
  rw [mul_comm]
  exact (div_le_iff₀ hs).mp (by linarith)

private theorem sample_domain {h : ℕ} {s x y : ℝ} (hh : 0 ≤ (h : ℝ))
    (hcut : 3 ≤ s * h) (hx : s ≤ x) (hy : s ≤ y) :
    2 ≤ x * h ∧ 3 ≤ meshWidth h y ∧ s * h ≤ x * h ∧ s * h ≤ meshWidth h y := by
  have ht := mul_le_mul_of_nonneg_right hx hh
  have hw : s * h ≤ (meshWidth h y : ℝ) :=
    (mul_le_mul_of_nonneg_right hy hh).trans (Nat.le_ceil _)
  exact ⟨(by norm_num : (2 : ℝ) ≤ 3).trans (hcut.trans ht),
    by exact_mod_cast hcut.trans hw, ht, hw⟩

private theorem mesh_step_tendsto {F : Filter ℝ} {h : ℝ → ℕ} (hh : Tendsto h F atTop) :
    Tendsto (fun β => 1 / (h β : ℝ)) F (𝓝 0) := by
  simpa only [one_div, Function.comp_def] using
    (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp (tendsto_natCast_atTop_atTop.comp hh)

private theorem meshWidth_close {h : ℕ} {y : ℝ} (hh : 0 < (h : ℝ)) (hy : 0 ≤ y) :
    |(meshWidth h y : ℝ) / h - y| < 1 / h := by
  obtain ⟨hlo, hhi⟩ := CountScaledMesh.scaled_ceil_bounds hy hh
  change |(⌈y * (h : ℝ)⌉₊ : ℝ) / h - y| < 1 / h
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith

private theorem meshWidth_tendsto {F : Filter ℝ} {h : ℝ → ℕ} {y : ℝ}
    (hh : Tendsto h F atTop) (hy : 0 ≤ y) :
    Tendsto (fun β => (meshWidth (h β) y : ℝ) / h β) F (𝓝 y) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [tendsto_atTop.mp hh 1, (mesh_step_tendsto hh).eventually_lt_const hε]
    with β hβ hstep
  have hpos : 0 < (h β : ℝ) := by exact_mod_cast (hβ : 0 < h β)
  rw [Real.dist_eq]
  exact (meshWidth_close hpos hy).trans hstep

private theorem sample_bounds {F : Filter ℝ} {h : ℝ → ℕ} {g : ℝ → ℝ → ℕ → ℝ}
    {s C x y : ℝ} (hh : Tendsto h F atTop) (hs : 0 < s) (hx : s ≤ x) (hy : s ≤ y)
    (hbound : ∀ᶠ β in F, ∀ (t : ℝ) (w : ℕ), 2 ≤ t → 3 ≤ w →
      s * h β ≤ t → s * h β ≤ w → 0 ≤ g β t w ∧ g β t w ≤ C * t * w / (h β : ℝ) ^ 2) :
    ∀ᶠ β in F, 0 ≤ sample h g x y β ∧
      sample h g x y β ≤ C * x * ((meshWidth (h β) y : ℝ) / h β) := by
  filter_upwards [eventually_large_mesh hh hs, hbound] with β ⟨hpos, hcut⟩ hb
  obtain ⟨ht, hw, hst, hsw⟩ := sample_domain hpos.le hcut hx hy
  obtain ⟨h₀, h₁⟩ := hb _ _ ht hw hst hsw
  refine ⟨h₀, h₁.trans_eq ?_⟩
  field_simp

private theorem exists_sample_limit {U : Ultrafilter ℝ} {f v : ℝ → ℝ} {B z : ℝ}
    (hB : 0 ≤ B) (hv : Tendsto v (U : Filter ℝ) (𝓝 z))
    (hf : ∀ᶠ β in (U : Filter ℝ), 0 ≤ f β ∧ f β ≤ B * v β) :
    ∃ L, Tendsto f (U : Filter ℝ) (𝓝 L) ∧ 0 ≤ L ∧ L ≤ B * z := by
  have hmem : Icc 0 (B * (z + 1)) ∈ Ultrafilter.map f U := by
    apply Ultrafilter.mem_map.mpr
    filter_upwards [hf, hv.eventually_lt_const (lt_add_of_pos_right z zero_lt_one)]
      with β ⟨h₀, h₁⟩ hvβ
    exact ⟨h₀, h₁.trans (mul_le_mul_of_nonneg_left hvβ.le hB)⟩
  obtain ⟨L, hL, ht⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hmem
  rw [Ultrafilter.coe_map] at ht
  exact ⟨L, ht, hL.1, le_of_tendsto_of_tendsto ht (tendsto_const_nhds.mul hv)
    (hf.mono fun _ h => h.2)⟩

private theorem moving_tendsto {F : Filter ℝ} {h : ℝ → ℕ}
    {g : ℝ → ℝ → ℕ → ℝ} {t : ℝ → ℝ} {w : ℝ → ℕ} {x y L : ℝ}
    (hL : CountConvergesAt F h g x y L)
    (hlegal : ∀ᶠ β in F, 2 ≤ t β ∧ 3 ≤ w β)
    (ht : Tendsto (fun β => t β / h β) F (𝓝 x))
    (hw : Tendsto (fun β => (w β : ℝ) / h β) F (𝓝 y)) :
    Tendsto (fun β => g β (t β) (w β)) F (𝓝 L) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨η, hη, hg⟩ := hL ε hε
  filter_upwards [hg, hlegal, Metric.tendsto_nhds.mp ht η hη, Metric.tendsto_nhds.mp hw η hη]
    with β hgβ ⟨ht₀, hw₀⟩ htβ hwβ
  simp only [Real.dist_eq] at htβ hwβ ⊢
  exact hgβ _ _ ht₀ hw₀ htβ hwβ

private theorem convergesAt_of_sample {F : Filter ℝ} {h : ℝ → ℕ} {g : ℝ → ℝ → ℕ → ℝ}
    {s C x y L : ℝ} (hs : 0 < s) (hC : 0 < C) (hx : s < x) (hy : s < y)
    (hh : Tendsto h F atTop) (hmesh : ∀ᶠ β in F, CountMesh (g β))
    (hbound : ∀ᶠ β in F, ∀ (t : ℝ) (w : ℕ), 2 ≤ t → 3 ≤ w →
      s * h β ≤ t → s * h β ≤ w → 0 ≤ g β t w ∧ g β t w ≤ C * t * w / (h β : ℝ) ^ 2)
    (hL : Tendsto (sample h g x y) F (𝓝 L)) :
    CountConvergesAt F h g x y L := by
  let a := (s + min x y) / 2
  let b := max x y + 1
  have hmin : s < min x y := lt_min hx hy
  have ha : s < a := by dsimp [a]; linarith
  have ham : a < min x y := by dsimp [a]; linarith
  have hab : a ≤ b := by
    have h := (min_le_left x y).trans (le_max_left x y)
    dsimp [b]
    linarith
  obtain ⟨M, hM, h₀, _, hmesh_le⟩ := CountScaledMesh.proof s C a b hs hC ha hab
  intro ε hε
  let η := min (min (min x y - a) (b - max x y)) (ε / (8 * M))
  have hη : 0 < η := lt_min (lt_min (sub_pos.mpr ham) (by dsimp [b]; linarith))
    (by positivity)
  have hηa : η ≤ min x y - a := (min_le_left ..).trans (min_le_left ..)
  have hηb : η ≤ b - max x y := (min_le_left ..).trans (min_le_right ..)
  have hbox {z z₀ : ℝ} (hlo : min x y ≤ z₀) (hhi : z₀ ≤ max x y)
      (hz : |z - z₀| < η) : z ∈ Icc a b := by
    have hz' := abs_lt.mp hz
    exact ⟨by linarith [hz'.1], by linarith [hz'.2]⟩
  have hη_bound : 8 * (M * η) ≤ ε := by
    have hηM : η ≤ ε / (8 * M) := min_le_right ..
    have := (le_div_iff₀ (by positivity : 0 < 8 * M)).mp hηM
    nlinarith only [this]
  refine ⟨η, hη, ?_⟩
  filter_upwards [eventually_large_mesh hh hs, tendsto_atTop.mp hh h₀, hmesh, hbound,
    (mesh_step_tendsto hh).eventually_lt_const hη,
    Metric.tendsto_nhds.mp hL (ε / 2) (half_pos hε)]
    with β ⟨hpos, hcut⟩ hh₀ hm hb hstep hsample t w ht hw htx hwy
  obtain ⟨ht₀, hw₀, _, _⟩ := sample_domain hpos.le hcut hx.le hy.le
  have htime : (x * h β) / h β = x := by field_simp
  have hround := meshWidth_close hpos (hs.le.trans hy.le)
  have hmx : (x * h β) / h β ∈ Icc a b := by
    rw [htime]
    exact hbox (min_le_left ..) (le_max_left ..) (by simpa only [sub_self, abs_zero] using hη)
  have hmy := hbox (min_le_right x y) (le_max_right x y) (hround.trans hstep)
  have hclose := hmesh_le (h β) (g β) hh₀ hm hb t (x * h β) w (meshWidth (h β) y)
    ht ht₀ hw hw₀ (hbox (min_le_left ..) (le_max_left ..) htx) hmx
    (hbox (min_le_right ..) (le_max_right ..) hwy) hmy
  have hwidth : |(w : ℝ) / h β - (meshWidth (h β) y : ℝ) / h β| < η + η := calc
    _ ≤ |(w : ℝ) / h β - y| + |y - (meshWidth (h β) y : ℝ) / h β| := abs_sub_le ..
    _ < _ := add_lt_add hwy ((abs_sub_comm _ _).trans_lt (hround.trans hstep))
  have herr : |g β t w - sample h g x y β| < ε / 2 := by
    rw [htime] at hclose
    refine hclose.trans_lt ?_
    calc
      _ < M * (η + (η + η) + η) :=
        mul_lt_mul_of_pos_left (add_lt_add (add_lt_add htx hwidth) hstep) hM
      _ ≤ _ := by linarith only [hη_bound]
  rw [Real.dist_eq] at hsample
  exact (abs_sub_le ..).trans_lt (by linarith only [herr, hsample])

private theorem convex_limit {F : Filter ℝ} [F.NeBot] {h : ℝ → ℕ} {g : ℝ → ℝ → ℕ → ℝ}
    {s y : ℝ} {G : ℝ → ℝ → ℝ} (hs : 0 < s) (hy : s < y)
    (hh : Tendsto h F atTop) (hmesh : ∀ᶠ β in F, CountMesh (g β))
    (hG : ∀ x > s, Tendsto (sample h g x y) F (𝓝 (G x y))) :
    ConvexOn ℝ (Ioi s) (fun x => G x y) := by
  refine ⟨convex_Ioi s, ?_⟩
  intro x hx z hz a b ha hb hab
  have hcomb : a • x + b • z ∈ Ioi s := convex_Ioi s hx hz ha hb hab
  change G (a • x + b • z) y ≤ a * G x y + b * G z y
  refine le_of_tendsto_of_tendsto (hG _ hcomb)
    ((tendsto_const_nhds.mul (hG x hx)).add (tendsto_const_nhds.mul (hG z hz))) ?_
  filter_upwards [eventually_large_mesh hh hs, hmesh] with β ⟨hpos, hcut⟩ hm
  obtain ⟨htx, hw, _, _⟩ := sample_domain hpos.le hcut (mem_Ioi.mp hx).le hy.le
  obtain ⟨htz, _, _, _⟩ := sample_domain hpos.le hcut (mem_Ioi.mp hz).le hy.le
  have hc := (hm.1 _ hw).1.2 (mem_Ici.mpr htx) (mem_Ici.mpr htz) ha hb hab
  simpa only [sample, smul_eq_mul, add_mul, mul_assoc] using hc

private theorem antitone_limit {F : Filter ℝ} [F.NeBot] {h : ℝ → ℕ}
    {g : ℝ → ℝ → ℕ → ℝ} {s y : ℝ} {G : ℝ → ℝ → ℝ} (hs : 0 < s) (hy : s < y)
    (hh : Tendsto h F atTop) (hmesh : ∀ᶠ β in F, CountMesh (g β))
    (hG : ∀ x > s, Tendsto (sample h g x y) F (𝓝 (G x y))) :
    AntitoneOn (fun x => G x y / (x * y)) (Ioi s) := by
  intro x hx z hz hxz
  have hxpos : 0 < x := hs.trans hx
  have hzpos : 0 < z := hs.trans hz
  have hypos := hs.trans hy
  have hle : G z y * x ≤ G x y * z := by
    refine le_of_tendsto_of_tendsto ((hG z hz).mul tendsto_const_nhds)
      ((hG x hx).mul tendsto_const_nhds) ?_
    filter_upwards [eventually_large_mesh hh hs, hmesh] with β ⟨hpos, hcut⟩ hm
    obtain ⟨htx, hw, _, _⟩ := sample_domain hpos.le hcut (mem_Ioi.mp hx).le hy.le
    obtain ⟨htz, _, _, _⟩ := sample_domain hpos.le hcut (mem_Ioi.mp hz).le hy.le
    have hcomp := (hm.1 _ hw).2 (mem_Ici.mpr htx) (mem_Ici.mpr htz)
      (mul_le_mul_of_nonneg_right hxz hpos.le)
    have hwpos : 0 < (meshWidth (h β) y : ℝ) := by
      exact_mod_cast (show 0 < meshWidth (h β) y from (by decide : 0 < 3).trans_le hw)
    have hcross := (div_le_div_iff₀ (by positivity) (by positivity)).mp hcomp
    refine le_of_mul_le_mul_right ?_ (mul_pos hpos hwpos)
    simpa only [sample, mul_assoc] using hcross
  exact (div_le_div_iff₀ (mul_pos hzpos hypos) (mul_pos hxpos hypos)).mpr
    (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hle hypos.le)

private theorem symmetric_limit {F : Filter ℝ} [F.NeBot] {h : ℝ → ℕ}
    {g : ℝ → ℝ → ℕ → ℝ} {s x y A B : ℝ} (hs : 0 < s) (hx : s < x) (hy : s < y)
    (hh : Tendsto h F atTop) (hm : ∀ᶠ β in F, CountMesh (g β))
    (hxy : CountConvergesAt F h g x y A) (hyx : CountConvergesAt F h g y x B) :
    A = B := by
  have hlarge {z : ℝ} (hz : s < z) : ∀ᶠ β in F, 3 ≤ meshWidth (h β) z := by
    filter_upwards [eventually_large_mesh hh hs] with β ⟨hpos, hcut⟩
    exact (sample_domain hpos.le hcut hz.le hz.le).2.1
  have hrounded {x' y' L : ℝ} (hx' : s < x') (hy' : s < y')
      (hL : CountConvergesAt F h g x' y' L) :
      Tendsto (fun β => g β (meshWidth (h β) x') (meshWidth (h β) y')) F (𝓝 L) := by
    refine moving_tendsto hL ?_ (meshWidth_tendsto hh (hs.trans hx').le)
      (meshWidth_tendsto hh (hs.trans hy').le)
    filter_upwards [hlarge hx', hlarge hy'] with β h₁ h₂
    exact ⟨by exact_mod_cast (by omega : 2 ≤ meshWidth (h β) x'), h₂⟩
  have hsym : (fun β => g β (meshWidth (h β) x) (meshWidth (h β) y))
      =ᶠ[F] (fun β => g β (meshWidth (h β) y) (meshWidth (h β) x)) := by
    filter_upwards [hm, hlarge hx, hlarge hy] with β hmβ hxβ hyβ
    exact hmβ.2.1 _ _ hxβ hyβ
  exact tendsto_nhds_unique ((hrounded hx hy hxy).congr' hsym) (hrounded hy hx hyx)

end CountCompactness

open CountCompactness in
theorem CountCompactness.proof : CountCompactness.Stmt := by
  intro h g s C hs hC hh hm hb U hU
  have hhU := hh.mono_left hU
  have hmU := hm.filter_mono hU
  have hbU := hb.filter_mono hU
  have hex (x y : ℝ) : ∃ L, s < x → s < y →
      Tendsto (sample h g x y) (U : Filter ℝ) (𝓝 L) ∧ 0 ≤ L ∧ L ≤ C * x * y := by
    by_cases hxy : s < x ∧ s < y
    · obtain ⟨hx, hy⟩ := hxy
      have hCx : 0 ≤ C * x := mul_nonneg hC.le (hs.trans hx).le
      obtain ⟨L, hL⟩ := exists_sample_limit hCx (meshWidth_tendsto hhU (hs.trans hy).le)
        (sample_bounds hhU hs hx.le hy.le hbU)
      exact ⟨L, fun _ _ => hL⟩
    · exact ⟨0, fun hx hy => (hxy ⟨hx, hy⟩).elim⟩
  choose G hG using hex
  have hconverges (x : ℝ) (hx : s < x) (y : ℝ) (hy : s < y) :
      CountConvergesAt (U : Filter ℝ) h g x y (G x y) :=
    convergesAt_of_sample hs hC hx hy hhU hmU hbU (hG x y hx hy).1
  refine ⟨G, ?_, ?_⟩
  · intro x hx y hy
    exact ⟨hconverges x hx y hy,
      symmetric_limit hs hx hy hhU hmU (hconverges x hx y hy) (hconverges y hy x hx),
      (hG x y hx hy).2⟩
  · intro y hy
    have ht (x : ℝ) (hx : s < x) := (hG x y hx hy).1
    exact ⟨convex_limit hs hy hhU hmU ht, antitone_limit hs hy hhU hmU ht⟩

end SigmaModel
