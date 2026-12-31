module

public import SigmaModel.Statements.Exp.ProductStages
public import SigmaModel.Proofs.Exp.ReferenceWindows.ReferenceDiagonal
public import SigmaModel.Proofs.Exp.ReferenceWindows.PrecisionSupport
public import SigmaModel.Proofs.Exp.ReferenceWindows.Scales

/-!
# FreeReferenceWindows
The full free windows away from marks lift to the reference windows of L1425–L1427 and L1499.
-/

public section

open scoped Matrix

namespace SigmaModel

namespace ExpReferenceWindows

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']

private theorem sites_univ [Fintype G'] (X : StepOn 𝕜 n G G')
    (hg : X.g.IsLawful) (hc : Periods.IsCoarse X.g X.T X.T') (x : G) :
    x ∈ X.sites Finset.univ := by
  classical
  obtain ⟨⟨Y, k⟩, h⟩ := (sitesEquiv hg hc).surjective x
  have he : X.T.siteOf X.g X.T' Y k.val = x := h
  exact Finset.mem_biUnion.mpr ⟨Y, Finset.mem_univ _, Finset.mem_image.mpr ⟨k, k.property, he⟩⟩

private theorem window_free [Fintype G'] (X : StepOn 𝕜 n G G')
    (hg : X.g.IsLawful) (hc : Periods.IsCoarse X.g X.T X.T') (m : Finset (Mark G G'))
    {x y : G} (hx : ¬ X.Near m 4 (X.T.sitePlace x)) (hy : X.T.dist y x ≤ X.range) :
    y ∈ X.free Finset.univ m := by
  classical
  refine Finset.mem_filter.mpr ⟨sites_univ X hg hc y, ?_⟩
  rintro ⟨k, hk, hky⟩
  apply hx
  refine ⟨k, hk, (placeDist_move X.T x y _).trans ?_⟩
  have hr : (X.range : ℝ) ≤ X.M := by
    exact_mod_cast Nat.div_le_self X.M (10 ^ 5)
  change X.T.dist y x + X.T.placeDist (X.T.sitePlace y) (markPlace X.g X.T X.T' k) ≤
    4 * X.M
  change X.T.placeDist (X.T.sitePlace y) (markPlace X.g X.T X.T' k) ≤ 3 * X.M at hky
  linarith

private noncomputable def liftWindow (T : Periods G) [DecidableEq G]
    (S : Finset G) (x : G) {r s : ℝ} (hr : 0 ≤ r) (hT : T.Long s) (hs : 2 * r < s)
    (hS : ∀ y, T.dist y x ≤ r → y ∈ S) :
    window Periods.plane.dist (planeBall (T.lift x) (3 * r + 3)) r (T.lift x) ≃
      window T.dist S r x := by
  classical
  have hnorm {z : Lattice} (hz :
      z ∈ window Periods.plane.dist (planeBall (T.lift x) (3 * r + 3)) r (T.lift x)) :
      euclNorm (z - T.lift x) ≤ r := (mem_reference_window _ _ hr).mp hz
  refine Equiv.ofBijective (fun z => ⟨T.proj z.val, ?_⟩) ⟨?_, ?_⟩
  · have hd := ObsTorus.dist_sub_le T z.val (T.lift x)
    rw [T.proj_lift] at hd
    exact Finset.mem_filter.mpr ⟨hS _ (hd.trans (hnorm z.property)), hd.trans (hnorm z.property)⟩
  · intro u v huv
    apply Subtype.ext
    refine eq_of_proj_eq T hT (congrArg Subtype.val huv) ?_
    have h := ObsTorus.euclNorm_add_le (u.val - T.lift x) (-(v.val - T.lift x))
    rw [ObsTorus.euclNorm_neg, show u.val - T.lift x + -(v.val - T.lift x) =
      u.val - v.val by abel] at h
    exact lt_of_le_of_lt (h.trans (add_le_add (hnorm u.property) (hnorm v.property))) (by linarith)
  · intro y
    obtain ⟨z, hz, hd⟩ := ObsTorus.exists_shortest T y.val x
    have hn : euclNorm (T.lift x - z - T.lift x) ≤ r := by
      rw [show T.lift x - z - T.lift x = -z by abel, ObsTorus.euclNorm_neg, hd]
      exact (Finset.mem_filter.mp y.property).2
    refine ⟨⟨T.lift x - z, (mem_reference_window _ _ hr).mpr hn⟩, Subtype.ext ?_⟩
    change T.proj (T.lift x - z) = y.val
    rw [map_sub, T.proj_lift, hz]
    abel

private theorem cut_gram_on_lift (X : StepOn 𝕜 n G G')
    (hg : X.g.IsLawful) (hc : Periods.IsCoarse X.g X.T X.T') {ε : EdgeCoef}
    (hroot : X.O.root = edgeKer ε) (ha : X.O.avg = X.g.avg)
    (habs : ObsFold.AbsBound X.O.root) {p : ℝ} (hT : X.T.Long p)
    {x y : Lattice} (hxy : euclNorm (x - y) + (2 * cutRange X.M + 4 * X.g.side + 4 : ℝ) < p) :
    X.prec (X.T.proj x) (X.T.proj y) = X.cutO.gram unitStep X.S.c₀ x y := by
  classical
  let A := X.cutO.gram unitStep X.S.c₀
  have hf := fold_cut_gram X.T X.T' hg hc (s := cutRange X.M) (c₀ := X.S.c₀) hroot ha habs
  change X.ker.gram X.T.step X.S.c₀ _ _ = A x y
  rw [show X.ker = (X.O.cut X.g (cutRange X.M)).fold X.T X.T' from rfl, ← hf]
  obtain ⟨Y, hY⟩ := lift_eq_add_grid hc x
  let a := X.g.mat *ᵥ Y
  have hp : X.T.proj a = 0 := by
    have h := congrArg X.T.proj hY
    rw [X.T.proj_lift, map_add] at h
    exact (add_left_cancel ((add_zero _).trans h)).symm
  let y' : {z : Lattice // X.T.proj z = X.T.proj y} :=
    ⟨y + a, by simp [hp]⟩
  change (∑' z : {z : Lattice // X.T.proj z = X.T.proj y}, A (X.T.lift (X.T.proj x)) z.val) =
    A x y
  rw [hY, tsum_eq_single y']
  · exact cut_gram_translate hroot ha Y x y
  · intro z hne
    by_contra hn
    have hq := cut_gram_support hg (Nat.cast_nonneg (cutRange X.M)) ha hn
    have hdist := ObsTorus.euclNorm_add_le (-(x + a - z.val)) (x - y)
    rw [ObsTorus.euclNorm_neg, show -(x + a - z.val) + (x - y) = z.val - y'.val by
      dsimp [y']; abel] at hdist
    exact hne (Subtype.ext (eq_of_proj_eq X.T hT (z.property.trans y'.property.symm)
      (hdist.trans_lt (by linarith))))

private theorem nu_eq_at_step [Fintype G'] (X : StepOn 𝕜 n G G')
    (hg : X.g.IsLawful) (hc : Periods.IsCoarse X.g X.T X.T') {ε : EdgeCoef}
    (hroot : X.O.root = edgeKer ε) (ha : X.O.avg = X.g.avg)
    (habs : ObsFold.AbsBound X.O.root) {p : ℝ} (hT : X.T.Long p)
    (hsize : (2 * X.range + (2 * cutRange X.M + 4 * X.g.side + 4) : ℝ) < p)
    (m : Finset (Mark G G')) (x : G) (hx : x ∈ X.free Finset.univ m)
    (hfar : ¬ X.Near m 4 (X.T.sitePlace x)) :
    X.nu Finset.univ m x = X.nuFree n (X.T.lift x) := by
  classical
  let r : ℝ := X.range
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hs : 2 * r < p := by
    have h : 0 ≤ (2 * cutRange X.M + 4 * X.g.side + 4 : ℝ) := by positivity
    linarith
  let f := liftWindow X.T (X.free Finset.univ m) x hr hT hs
    (fun _ => window_free X hg hc m hfar)
  have hxP : X.T.lift x ∈
      window Periods.plane.dist (planeBall (X.T.lift x) (3 * r + 3)) r (X.T.lift x) :=
    (mem_reference_window _ _ hr).mpr (by simpa [euclNorm] using hr)
  have hxT : x ∈ window X.T.dist (X.free Finset.univ m) r x := by
    have hd := ObsTorus.dist_le X.T (x := x) (y := x) (z := 0) (by simp)
    exact Finset.mem_filter.mpr ⟨hx, hd.trans (by simpa [euclNorm] using hr)⟩
  unfold StepOn.nu StepData.nuFree
  rw [plane_gram]
  congr 1
  symm
  refine windowLog_eq_of_equiv hxP hxT f (Subtype.ext (X.T.proj_lift x)) fun i j => ?_
  symm
  apply cut_gram_on_lift X hg hc hroot ha habs hT
  have hi := (mem_reference_window _ _ hr).mp i.property
  have hj := (mem_reference_window _ _ hr).mp j.property
  have h := ObsTorus.euclNorm_add_le (i.val - X.T.lift x) (-(j.val - X.T.lift x))
  rw [ObsTorus.euclNorm_neg, show i.val - X.T.lift x + -(j.val - X.T.lift x) =
    i.val - j.val by abel] at h
  have hij : euclNorm (i.val - j.val) ≤ 2 * (X.range : ℝ) := by
    dsimp [r] at hi hj
    linarith
  exact (add_le_add hij le_rfl).trans_lt hsize

end ExpReferenceWindows

open ExpReferenceWindows in
theorem FreeReferenceWindows.proof : FreeReferenceWindows.Stmt := by
  intro n Cl hn hCl
  refine ⟨0, 1, 0, fun L hL σ a => ⟨1, le_rfl, fun W _ =>
    ⟨1, le_rfl, fun Kc _ => ⟨100, by norm_num, fun P _ =>
      ⟨max (Real.exp 1) (stiffGamma n L + 2), ?_⟩⟩⟩⟩⟩
  intro H hH k hk X₀ h₀ 𝕜 _ G G' _ _ X r δ κ hX hR _ m x hx hfar
  rw [← hX] at h₀
  obtain ⟨ε, _, _, _, hK, _⟩ := h₀.kernels
  have hg := hK.grid.lawful
  have hroot := hK.step.2.2.2.1
  have ha := hK.step.2.2.1
  have habs := ObsFold.AbsBound.of_weighted hCl.c_pos.le
    (fun _ _ => ObsTorus.euclNorm_nonneg _) hK.bounded.root
  have hT := long_fine hg hR.coarse hR.long
  obtain ⟨hM', hM⟩ := window_scale_bounds (gamma_nonneg hn hL) hk hH h₀.scaleM.1 h₀.scaleM.2
  have hs : (1 : ℝ) ≤ X.g.side := by exact_mod_cast hg.side_pos
  have hm' : (1 : ℝ) ≤ X.M' := by exact_mod_cast hM'
  have hm : (X.M : ℝ) ≤ 4 * X.M' := by exact_mod_cast hM
  have hr : (X.range : ℝ) ≤ X.M := by exact_mod_cast Nat.div_le_self X.M (10 ^ 5)
  have hcut : (cutRange X.M : ℝ) ≤ X.M := by
    exact_mod_cast (Nat.div_le_self (X.M / 10 ^ 5) 10).trans (Nat.div_le_self X.M (10 ^ 5))
  have h₁ := le_mul_of_one_le_left (show (0 : ℝ) ≤ X.M' by positivity) hs
  have h₂ := le_mul_of_one_le_right (show (0 : ℝ) ≤ X.g.side by positivity) hm'
  exact nu_eq_at_step X hg hR.coarse hroot ha habs hT (by nlinarith) m x hx hfar

end SigmaModel
