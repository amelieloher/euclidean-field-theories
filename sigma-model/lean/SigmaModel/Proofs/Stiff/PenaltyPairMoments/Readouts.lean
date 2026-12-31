module

public import SigmaModel.Proofs.Stiff.PenaltyPairMoments.Geometry
public import SigmaModel.Proofs.Compact.Minimum.Chart

/-! # PenaltyPairMoments: jets of the two centre readouts, P2:L2688–2693. -/

public section

namespace SigmaModel.PenaltyPairMoments

open Compact Stiff ConditionalTaylor Set Filter
open scoped Topology

noncomputable section

variable {g : Grid} {d : ℕ}

/-- The two endpoint fields, in the fixed local gauges of the interpolation. -/
structure Endpoints (g : Grid) (d : ℕ) where
  D : ConditionalData g d
  V₀ : Config g.Y (d+1)
  V₁ : Config g.Y (d+1)
  E₀ : Frame d g.X
  E₁ : Frame d g.X
  frame₀ : Stiff.IsFrame (D.pred V₀) E₀
  frame₁ : Stiff.IsFrame (D.pred V₁) E₁
  t : ℝ
  t_nonneg : 0 ≤ t
  t_le : t ≤ 1
  r : ℝ
  rate_pos : 0 < r

namespace Endpoints

variable (A : Endpoints g d)

@[expose] def dist (x : g.X) : ℝ := changedDist A.V₀ A.V₁ (g.index x)

@[expose] def scale (x : g.X) : ℝ := Real.exp (A.r * A.dist x)

@[expose] def base (z : EuclidCoords g.X d) : Phase g d := (pairPoint g d A.t, z)

@[expose] def spin (A : Endpoints g d) (V : Config g.Y (d+1)) (x : g.X) : Phase g d → Amb (d+1) :=
  pull V (normalizedExtension (fun W => (A.D.centres W x : Amb (d+1))))

@[expose] def frame (A : Endpoints g d) (V : Config g.Y (d+1)) (E : Frame d g.X)
    (x : g.X) (u : Amb d) : Phase g d → Amb (d+1) :=
  pull V (normalizedExtension (fun W => A.D.localFrame V E W x u))

abbrev jets (x : g.X) (z : EuclidCoords g.X d) (U : Set (Phase g d))
    (hU : IsOpen U) (hp : A.base z ∈ U) (ls : List (Label g d)) : JetData (Phase g d) g.Y where
  U := U
  isOpen := hU
  p := A.base z
  mem := hp
  m := ls.length
  dir i := directions (A.scale x) (ls.get i)
  lab i := labelBlock x (ls.get i)
  δ y w := siteDist y w
  δ_nonneg _ _ := Nat.cast_nonneg _
  δ_triangle a b c := by exact_mod_cast Bg.PathGeometry.dist_triangle a b c
  τ := 1
  τ_pos := one_pos
  τ_le := le_rfl
  r := A.r
  r_nonneg := A.rate_pos.le

theorem env_eq {x : g.X} {z : EuclidCoords g.X d} {U : Set (Phase g d)}
    {hU : IsOpen U} {hp : A.base z ∈ U} {ls : List (Label g d)} {m : ℕ}
    (I : Fin m → Fin ls.length) (C : ℝ) (κ : ℤ) :
    let Q := A.jets x z U hU hp ls
    Q.env (g.index x) κ C 0 I = C * Real.exp (-A.r * Q.reach (g.index x) I) := by
  dsimp only
  unfold JetData.env JetData.wt
  rw [max_eq_right (JetData.reach_nonneg _)]
  simp

theorem scale_pos (x : g.X) : 0 < A.scale x := Real.exp_pos _

theorem one_le_scale (x : g.X) : 1 ≤ A.scale x := by
  exact Real.one_le_exp (mul_nonneg A.rate_pos.le (changedDist_nonneg _ _ _))

theorem spin_base (V : Config g.Y (d+1)) (x : g.X) (z : EuclidCoords g.X d) :
    A.spin V x (A.base z) = (A.D.centres V x : Amb (d+1)) := by
  rw [spin, base, pull_base]
  unfold coarseBase
  rw [CompactLocalCentres.normalizedExtension_coe]

theorem frame_base {V : Config g.Y (d+1)} {E : Frame d g.X}
    (hE : Stiff.IsFrame (A.D.pred V) E) (x : g.X) (u : Amb d) (z : EuclidCoords g.X d) :
    A.frame V E x u (A.base z) = E x u := by
  rw [frame, base, pull_base]
  unfold coarseBase
  rw [CompactLocalCentres.normalizedExtension_coe]
  exact ConditionalFrameTransport.transport_self ((hE x).2.2 u)

theorem spin_agree_near {j : ℕ} (hS : g.LocalCentres A.D.tests.τ j A.D.centres)
    {x : g.X} (hx : (2*j : ℝ) < A.dist x) (z : EuclidCoords g.X d) :
    A.spin A.V₁ x =ᶠ[𝓝 (A.base z)] A.spin A.V₀ x := by
  have hne (V : Config g.Y (d+1)) :
      ∀ᶠ p in 𝓝 (A.base z), ∀ y, (coarseBase V + increment p) y ≠ 0 := by
    refine eventually_all.mpr fun y => ?_
    have hcont : Continuous (fun p : Phase g d => (coarseBase V + increment p) y) :=
      (continuous_apply y).comp (continuous_const.add increment.continuous)
    refine hcont.continuousAt.eventually_ne ?_
    simpa [base, increment_base, coarseBase] using ne_zero_of_mem_unit_sphere (V y)
  filter_upwards [hne A.V₀, hne A.V₁] with p hp₀ hp₁
  unfold spin pull normalizedExtension
  rw [dite_eq_left hp₀, dite_eq_left hp₁]
  apply congrArg Subtype.val
  refine hS.2.1 _ _ x fun y hy => ?_
  have h := centre_agree hx y hy
  apply Subtype.ext
  change hat ((coarseBase A.V₁ + increment p) y) =
    hat ((coarseBase A.V₀ + increment p) y)
  simp only [Pi.add_apply, coarseBase, h]

end Endpoints

/-- The ambient spin and frame functions are smooth on open sets at the respective endpoints. -/
theorem frame_open (D : ConditionalData g d) (V : Config g.Y (d+1))
    (E : Frame d g.X) (hE : Stiff.IsFrame (D.pred V) E) (x : g.X) :
    ∃ U : Set (Ambient g d), IsOpen U ∧ coarseBase V ∈ U ∧ ∀ u : Amb d,
      ContDiffOn ℝ (⊤ : ℕ∞)
        (normalizedExtension (fun W => D.localFrame V E W x u)) U := by
  let S := {w : Ambient g d | ∀ y, w y ≠ 0}
  have hS : IsOpen S := by
    have he : S = ⋂ y : g.Y, (fun w : Ambient g d => w y) ⁻¹' {w | w ≠ 0} := by
      ext w
      simp [S]
    rw [he]
    exact isOpen_iInter_of_finite fun y => isOpen_ne.preimage (continuous_apply y)
  have hpS : coarseBase V ∈ S := fun y => ne_zero_of_mem_unit_sphere (V y)
  let raw : Ambient g d → Amb (d+1) :=
    fun w => ∑ y, g.P D.φ D.incoming.K x y • hat (w y)
  have hraw : ContDiffOn ℝ (⊤ : ℕ∞) raw S := by
    refine ContDiffOn.sum fun y _ => ContDiffOn.const_smul _ ?_
    exact (ConditionalTaylor.hat_contDiffOn (d+1)).comp
      (contDiff_apply ℝ (Amb (d+1)) y).contDiffOn (fun w hw => hw y)
  have hbase : hat (raw (coarseBase V)) = D.pred V x := by
    simp only [raw, coarseBase, CompactMinimumTools.hat_coe]
    rfl
  have hn : raw (coarseBase V) ≠ 0 := by
    intro he
    rw [he, hat, smul_zero] at hbase
    have h := (hE x).1
    rw [← hbase, norm_zero] at h
    norm_num at h
  let O := S ∩ raw ⁻¹' {w | w ≠ 0}
  have hO : IsOpen O := hraw.continuousOn.isOpen_inter_preimage hS isOpen_ne
  have hpO : coarseBase V ∈ O := ⟨hpS, hn⟩
  have hpred : ContDiffOn ℝ (⊤ : ℕ∞) (hat ∘ raw) O :=
    (ConditionalTaylor.hat_contDiffOn (d+1)).comp (hraw.mono inter_subset_left) inter_subset_right
  let den := fun w => 1 + inner ℝ (D.pred V x) (hat (raw w))
  have hd : ContDiffOn ℝ (⊤ : ℕ∞) den O :=
    contDiffOn_const.add (contDiffOn_const.inner ℝ hpred)
  let U := O ∩ den ⁻¹' {s | s ≠ 0}
  have hU : IsOpen U := hd.continuousOn.isOpen_inter_preimage hO isOpen_ne
  have hpb : coarseBase V ∈ U := by
    refine ⟨hpO, ?_⟩
    change 1 + inner ℝ (D.pred V x) (hat (raw (coarseBase V))) ≠ 0
    rw [hbase, real_inner_self_eq_norm_sq, (hE x).1]
    norm_num
  refine ⟨U, hU, hpb, fun u => ?_⟩
  refine ContDiffOn.congr (f := fun w => transport (D.pred V x) (hat (raw w)) (E x u)) ?_ ?_
  · have h := hpred.mono (t := U) inter_subset_left
    have hden := (hd.mono (t := U) inter_subset_left).inv fun w hw => hw.2
    simp only [transport, div_eq_mul_inv]
    exact contDiffOn_const.sub (((h.inner ℝ contDiffOn_const).mul hden).smul
      (contDiffOn_const.add h))
  · intro w hw
    have hne : ∀ y, w y ≠ 0 := hw.1.1
    rw [normalizedExtension, dite_eq_left hne]
    rfl


namespace Endpoints

variable (A : Endpoints g d)

theorem bound_pull_pair {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : g.X} {z : EuclidCoords g.X d} {U : Set (Phase g d)} {hU : IsOpen U}
    {hp : A.base z ∈ U} {ls : List (Label g d)} {f₀ f₁ : Ambient g d → F} (c₀ c₁ : ℝ)
    (h₀ : ContDiffAt ℝ (⊤ : ℕ∞) f₀ (coarseBase A.V₀))
    (h₁ : ContDiffAt ℝ (⊤ : ℕ∞) f₁ (coarseBase A.V₁))
    {C : ℝ} (hC : 0 ≤ C)
    (hs : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => c₀ • pull A.V₀ f₀ p + c₁ • pull A.V₁ f₁ p) U)
    (hbound : ∀ (m : ℕ), m ≤ 8 → ∀ (y : Fin m → g.Y) (k : Fin m → Fin (d+1)),
      let v := fun i => Pi.single (y i) (EuclideanSpace.single (k i) (1 : ℝ))
      ‖c₀ • iteratedFDeriv ℝ m f₀ (coarseBase A.V₀) v +
        c₁ • iteratedFDeriv ℝ m f₁ (coarseBase A.V₁) v‖ ≤
        C * Real.exp (-A.r * ∑ i, (siteDist (g.index x) (y i) : ℝ))) :
    (A.jets x z U hU hp ls).Bd (g.index x) 8
      (fun p => c₀ • pull A.V₀ f₀ p + c₁ • pull A.V₁ f₁ p) 0 C 0 := by
  let Q := A.jets x z U hU hp ls
  refine ⟨hs, hC, fun m hm I => ?_⟩
  have smooth_pull (V : Config g.Y (d+1)) {f : Ambient g d → F}
      (hf : ContDiffAt ℝ (⊤ : ℕ∞) f (coarseBase V)) :
      ContDiffAt ℝ m (pull V f) (A.base z) := by
    have hb : coarseBase V + increment (A.base z) = coarseBase V := by
      simp [base, increment_base]
    rw [← hb] at hf
    have hc : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : Phase g d => coarseBase V + increment p)
        (A.base z) := contDiffAt_const.add increment.contDiff.contDiffAt
    exact (hf.comp (A.base z) hc).of_le (by simp)
  have hs₀ := smooth_pull A.V₀ h₀
  have hs₁ := smooth_pull A.V₁ h₁
  rw [A.env_eq]
  change ‖iteratedFDeriv ℝ m ((fun p => c₀ • pull A.V₀ f₀ p) +
    (fun p => c₁ • pull A.V₁ f₁ p)) (A.base z) (fun i => Q.dir (I i))‖ ≤ _
  rw [iteratedFDeriv_add_apply (hs₀.const_smul _) (hs₁.const_smul _), add_apply,
    iteratedFDeriv_const_smul_apply' hs₀, iteratedFDeriv_const_smul_apply' hs₁,
    smul_apply, smul_apply]
  change ‖c₀ • iteratedFDeriv ℝ m (pull A.V₀ f₀) (pairPoint g d A.t, z) _ +
    c₁ • iteratedFDeriv ℝ m (pull A.V₁ f₁) (pairPoint g d A.t, z) _‖ ≤ _
  rw [pull_jet _ _ _ h₀, pull_jet _ _ _ h₁]
  by_cases h : ∀ i, ∃ y k, ls.get (I i) = .inl (some (y, k))
  · choose y k hk using h
    have hv : (fun i => increment (Q.dir (I i))) =
        fun i => Pi.single (y i) (EuclideanSpace.single (k i) (1 : ℝ)) := by
      funext i
      change increment (directions (A.scale x) (ls.get (I i))) = _
      rw [increment_directions, hk i]
    rw [hv]
    refine (hbound m hm y k).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC)
    refine mul_le_mul_of_nonpos_left (JetData.reach_le I (by positivity) fun i => ?_)
      (neg_nonpos.mpr A.rate_pos.le)
    change (siteDist (g.index x) (labelBlock x (ls.get (I i))) : ℝ) ≤ _
    rw [hk i]
    exact Finset.single_le_sum
      (f := fun l => (siteDist (g.index x) (y l) : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ i)
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have hv : increment (Q.dir (I i)) = 0 := by
      change increment (directions (A.scale x) (ls.get (I i))) = 0
      rw [increment_directions]
      rcases he : ls.get (I i) with (_ | ⟨y, k⟩) | c
      · rfl
      · exact (hi y k he).elim
      · rfl
    rw [ContinuousMultilinearMap.map_coord_zero _ i hv,
      ContinuousMultilinearMap.map_coord_zero _ i hv]
    simpa only [smul_zero, add_zero, norm_zero] using mul_nonneg hC (Real.exp_nonneg _)

end Endpoints

end

end SigmaModel.PenaltyPairMoments


