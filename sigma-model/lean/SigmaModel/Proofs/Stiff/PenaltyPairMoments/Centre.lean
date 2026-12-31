module

public import SigmaModel.Proofs.Stiff.PenaltyPairMoments.EndpointJets

/-! # PenaltyPairMoments: jets of the interpolated centre, P2:L2688–2693. -/

public section

namespace SigmaModel.PenaltyPairMoments.Endpoints

open Compact Stiff ConditionalTaylor Set Filter
open scoped Topology

noncomputable section

variable {g : Grid} {d : ℕ} (A : Endpoints g d)

@[expose] def coord (V : Config g.Y (d+1)) (E : Frame d g.X) (x : g.X) (p : Phase g d) :
    Amb d :=
  ∑ k, inner ℝ (A.frame V E x (EuclideanSpace.single k 1) p) (A.spin V x p) •
    EuclideanSpace.single k 1

@[expose] def centre (x : g.X) (p : Phase g d) : Amb d :=
  (1 - p.1 none) • A.coord A.V₀ A.E₀ x p + p.1 none • A.coord A.V₁ A.E₁ x p

theorem coord_eq {V : Config g.Y (d+1)} {E : Frame d g.X} (x : g.X) (p : Phase g d)
    (hp : ∀ y, shiftedField V p.1 y ≠ 0) :
    A.coord V E x p = A.D.centreCoord (fun y => unitSpin (shiftedField V p.1 y) (hp y))
      (A.D.localFrame V E (fun y => unitSpin (shiftedField V p.1 y) (hp y))) x := by
  have hshift : coarseBase V + increment p = shiftedField V p.1 := by
    rw [increment_apply]
    rfl
  ext k
  unfold coord
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single k]
  · simp only [PiLp.smul_apply, smul_eq_mul]
    rw [show (EuclideanSpace.single k (1 : ℝ)).ofLp k = 1 by simp, mul_one]
    unfold frame spin pull
    rw [hshift, normalizedExtension, normalizedExtension, dite_eq_left hp, dite_eq_left hp]
    rfl
  · intro i _ hi
    simp [hi.symm]
  · simp

theorem coord_base {V : Config g.Y (d+1)} {E : Frame d g.X}
    (hE : Stiff.IsFrame (A.D.pred V) E) (x : g.X) (z : EuclidCoords g.X d) :
    A.coord V E x (A.base z) = A.D.centreCoord V E x := by
  ext k
  unfold coord
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single k]
  · simp only [PiLp.smul_apply, smul_eq_mul, A.frame_base hE, A.spin_base]
    rw [show (EuclideanSpace.single k (1 : ℝ)).ofLp k = 1 by simp, mul_one]
    rfl
  · intro i _ hi
    simp [hi.symm]
  · simp

theorem centre_base (x : g.X) (z : EuclidCoords g.X d) :
    A.centre x (A.base z) =
      (1-A.t) • A.D.centreCoord A.V₀ A.E₀ x + A.t • A.D.centreCoord A.V₁ A.E₁ x := by
  unfold centre
  rw [A.coord_base A.frame₀, A.coord_base A.frame₁]
  rfl

private theorem coord_bd {x : g.X} {z : g.Y} {Q : JetData (Phase g d) g.Y}
    {V : Config g.Y (d+1)} {E : Frame d g.X} {Cs Cf : ℝ}
    (hs : Q.Bd z 8 (A.spin V x) 0 Cs 0)
    (hf : ∀ k, Q.Bd z 8 (A.frame V E x (EuclideanSpace.single k 1)) 0 Cf 0) :
    Q.Bd z 8 (A.coord V E x) 0 (d * (2^8 * Cf * Cs)) 0 := by
  unfold coord
  have hh (k : Fin d) :=
    ((hf k).inner hs).clm_comp (ContinuousLinearMap.toSpanSingleton ℝ
      (EuclideanSpace.single k (1 : ℝ)))
  have hsum := JetData.Bd.sum Finset.univ fun k _ => hh k
  simpa [ContinuousLinearMap.toSpanSingleton_apply] using hsum

private theorem coord_diff_bd {x : g.X} {y : g.Y} {Q : JetData (Phase g d) g.Y}
    {Cs Cf Cd : ℝ}
    (hs : Q.Bd y 8 (A.spin A.V₁ x) 0 Cs 0)
    (hd : Q.Bd y 8 (fun p => A.scale x • (A.spin A.V₁ x p - A.spin A.V₀ x p)) 0 Cd 0)
    (hf : ∀ k, Q.Bd y 8 (A.frame A.V₀ A.E₀ x (EuclideanSpace.single k 1)) 0 Cf 0)
    (hfd : ∀ k, Q.Bd y 8 (fun p => A.scale x •
      (A.frame A.V₁ A.E₁ x (EuclideanSpace.single k 1) p -
        A.frame A.V₀ A.E₀ x (EuclideanSpace.single k 1) p)) 0 Cf 0) :
    Q.Bd y 8 (fun p => A.scale x • (A.coord A.V₁ A.E₁ x p - A.coord A.V₀ A.E₀ x p))
      0 (d * (2^8 * Cf * Cs + 2^8 * Cf * Cd)) 0 := by
  have hh (k : Fin d) :=
    (((hfd k).inner hs).add ((hf k).inner hd)).clm_comp
      (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single k (1 : ℝ)))
  have hsum := JetData.Bd.sum Finset.univ fun k _ => hh k
  have he :
      (fun p => A.scale x • (A.coord A.V₁ A.E₁ x p - A.coord A.V₀ A.E₀ x p)) =
        fun p => ∑ k : Fin d, (inner ℝ (A.scale x •
            (A.frame A.V₁ A.E₁ x (EuclideanSpace.single k 1) p -
              A.frame A.V₀ A.E₀ x (EuclideanSpace.single k 1) p)) (A.spin A.V₁ x p) +
          inner ℝ (A.frame A.V₀ A.E₀ x (EuclideanSpace.single k 1) p)
            (A.scale x • (A.spin A.V₁ x p - A.spin A.V₀ x p))) • EuclideanSpace.single k 1 := by
    funext p
    unfold coord
    rw [← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, RCLike.conj_to_real,
      ← sub_smul, smul_smul]
    congr 1
    ring
  rw [he]
  simpa [ContinuousLinearMap.toSpanSingleton_apply, mul_add] using hsum

private def mark : Phase g d →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (none : PairLabel g d)).comp (ContinuousLinearMap.fst ℝ _ _)

private theorem marker_bd {x : g.X} {z : EuclidCoords g.X d} {U : Set (Phase g d)}
    {hU : IsOpen U} {hp : A.base z ∈ U} {ls : List (Label g d)} :
    (A.jets x z U hU hp ls).Bd (g.index x) 8
      (fun p => (A.scale x)⁻¹ * (p.1 none - A.t)) 0 1 0 := by
  let Q := A.jets x z U hU hp ls
  let T : Phase g d →L[ℝ] ℝ := (A.scale x)⁻¹ • mark
  have hT : Q.DJ (g.index x) 8 T 0 1 0 := by
    refine JetData.DJ_clm T zero_le_one fun i => ?_
    change ‖T (directions (A.scale x) (ls.get i))‖ ≤
      1 * (1 : ℝ)^((0 : ℤ)-1) * Real.exp (-A.r * siteDist (g.index x) (labelBlock x (ls.get i)))
    rw [one_zpow, one_mul]
    rcases hi : ls.get i with (_ | ⟨y,k⟩) | c
    · simp [T, mark, directions, markScale, EuclidRecursion.jetDirection, labelBlock,
        siteDist, (A.scale_pos x).ne']
    · simp [T, mark, directions, markScale, EuclidRecursion.jetDirection,
        Pi.single_eq_of_ne, Real.exp_nonneg]
    · simp [T, mark, directions, markScale, EuclidRecursion.jetDirection, Real.exp_nonneg]
  have hb : T (A.base z) = (A.scale x)⁻¹ * A.t := rfl
  have hk : Q.Bd (g.index x) 8 (fun p => T p - T (A.base z)) 0 1 0 := by
    refine JetData.bd_of_DJ (T.contDiff.sub contDiff_const).contDiffOn zero_le_one ?_ ?_
    · intro m hm hm8 J
      rw [JetData.jet_sub_const T.contDiff.contDiffOn _ (by omega)]
      exact hT m hm hm8 J
    · change ‖T (A.base z) - T (A.base z)‖ ≤ _
      simp
  rw [hb] at hk
  convert hk using 2 with p
  change (A.scale x)⁻¹ * (p.1 none - A.t) = (A.scale x)⁻¹ * p.1 none - (A.scale x)⁻¹ * A.t
  ring

theorem centre_bd {x : g.X} {z : EuclidCoords g.X d} {U : Set (Phase g d)}
    {hU : IsOpen U} {hp : A.base z ∈ U} {ls : List (Label g d)} {Cs Cf Cd : ℝ}
    (hs₀ : (A.jets x z U hU hp ls).Bd (g.index x) 8 (A.spin A.V₀ x) 0 Cs 0)
    (hs₁ : (A.jets x z U hU hp ls).Bd (g.index x) 8 (A.spin A.V₁ x) 0 Cs 0)
    (hsd : (A.jets x z U hU hp ls).Bd (g.index x) 8
      (fun p => A.scale x • (A.spin A.V₁ x p - A.spin A.V₀ x p)) 0 Cd 0)
    (hf : ∀ k : Fin d,
      let Q := A.jets x z U hU hp ls
      let e := EuclideanSpace.single k 1
      Q.Bd (g.index x) 8 (A.frame A.V₀ A.E₀ x e) 0 Cf 0 ∧
      Q.Bd (g.index x) 8 (A.frame A.V₁ A.E₁ x e) 0 Cf 0 ∧
      Q.Bd (g.index x) 8
        (fun p => A.scale x • (A.frame A.V₁ A.E₁ x e p - A.frame A.V₀ A.E₀ x e p)) 0 Cf 0) :
    (A.jets x z U hU hp ls).Bd (g.index x) 8 (A.centre x) 0
      ((|1-A.t| + |A.t|) * (d * (2^8 * Cf * Cs)) +
        2^8 * (d * (2^8 * Cf * Cs + 2^8 * Cf * Cd))) 0 := by
  have h₀ := A.coord_bd hs₀ fun k => (hf k).1
  have h₁ := A.coord_bd hs₁ fun k => (hf k).2.1
  have hd := A.coord_diff_bd hs₁ hsd (fun k => (hf k).1) (fun k => (hf k).2.2)
  have hm := A.marker_bd (ls := ls) (hU := hU) (hp := hp) (x := x)
  have hsum := (((h₀.const_smul (1-A.t)).add (h₁.const_smul A.t)).add (hm.smul_fun hd))
  have he : A.centre x = fun p =>
      ((1-A.t) • A.coord A.V₀ A.E₀ x p + A.t • A.coord A.V₁ A.E₁ x p) +
      ((A.scale x)⁻¹ * (p.1 none - A.t)) •
        (A.scale x • (A.coord A.V₁ A.E₁ x p - A.coord A.V₀ A.E₀ x p)) := by
    funext p
    rw [centre, smul_smul, mul_comm ((A.scale x)⁻¹ * _), ← mul_assoc,
      mul_inv_cancel₀ (A.scale_pos x).ne', one_mul]
    module
  rw [he]
  convert hsum using 1
  norm_num
  ring


/-- A parameter neighbourhood for one site, valid at every value of the fine coordinates. -/
theorem centre_open_bounds {K ac C : ℝ} {j : ℕ}
    (hloc : g.LocalCentres A.D.tests.τ j A.D.centres)
    (hjet : g.CentreJetBound (4*A.D.tests.τ) K ac A.D.centres 8) (hac : 0 < ac)
    (hV₀ : A.V₀ ∈ chart (4*A.D.tests.τ)) (hV₁ : A.V₁ ∈ chart (4*A.D.tests.τ))
    (hf : A.FrameBounds C) (hτ : A.D.tests.τ ≤ 1) (x : g.X) :
    let Cs := max 1 |K| * Real.exp (A.r * (16*j))
    let Cd := 2 * Real.exp (A.r * (2*j)) * Cs
    let Cf := 2*(1+C)
    let M := d * (2^8 * Cf * Cs) + 2^8 * (d * (2^8 * Cf * Cs + 2^8 * Cf * Cd))
    ∃ U : Set (PairLabel g d → ℝ), ∃ hU : IsOpen U, ∃ hp : pairPoint g d A.t ∈ U,
      (∀ θ ∈ U, ∀ y, shiftedField A.V₀ θ y ≠ 0 ∧ shiftedField A.V₁ θ y ≠ 0) ∧
      ∀ (z : EuclidCoords g.X d) (ls : List (Label g d)),
        (A.jets x z (U ×ˢ univ) (hU.prod isOpen_univ) ⟨hp, trivial⟩ ls).Bd
          (g.index x) 8 (A.centre x) 0 M 0 := by
  obtain ⟨U₀, ho₀, hp₀, hf₀⟩ := frame_open A.D A.V₀ A.E₀ A.frame₀ x
  obtain ⟨U₁, ho₁, hp₁, hf₁⟩ := frame_open A.D A.V₁ A.E₁ A.frame₁ x
  let S := ambientChart (chart (4*A.D.tests.τ) : Set (Config g.Y (d+1)))
  have hS : IsOpen S := CompactLocalCentres.isOpen_ambientChart _
    (CompactLocalCentres.isOpen_chart _)
  have hshift (V : Config g.Y (d+1)) (p : Phase g d) :
      coarseBase V + increment p = shiftedField V p.1 := by
    rw [increment_apply]
    rfl
  have hbase (V : Config g.Y (d+1)) : shiftedField V (pairPoint g d A.t) = coarseBase V := by
    change shiftedField V (A.base 0).1 = _
    rw [← hshift V (A.base 0), base, increment_base, add_zero]
  have hcont (V : Config g.Y (d+1)) :
      ContDiff ℝ (⊤ : ℕ∞) (shiftedField V) := by
    have h := (contDiff_const (c := coarseBase V)).add (increment.contDiff.comp
      (contDiff_id.prodMk contDiff_const : ContDiff ℝ (⊤ : ℕ∞)
        (fun θ : PairLabel g d → ℝ => (θ, (0 : EuclidCoords g.X d)))))
    simpa only [Function.comp_def, hshift, id_eq] using h
  let U := (shiftedField A.V₀) ⁻¹' (U₀ ∩ S) ∩ (shiftedField A.V₁) ⁻¹' (U₁ ∩ S)
  have hU : IsOpen U := ((ho₀.inter hS).preimage (hcont _).continuous).inter
    ((ho₁.inter hS).preimage (hcont _).continuous)
  have hp : pairPoint g d A.t ∈ U := by
    refine ⟨?_, ?_⟩
    · change shiftedField A.V₀ (pairPoint g d A.t) ∈ U₀ ∩ S
      rw [hbase]; exact ⟨hp₀, CompactLocalCentres.ambientChart_coe _ _ hV₀⟩
    · change shiftedField A.V₁ (pairPoint g d A.t) ∈ U₁ ∩ S
      rw [hbase]; exact ⟨hp₁, CompactLocalCentres.ambientChart_coe _ _ hV₁⟩
  refine ⟨U, hU, hp, fun θ hθ y => ⟨hθ.1.2.1 y, hθ.2.2.1 y⟩, fun z ls => ?_⟩
  have hcomp (V : Config g.Y (d+1)) {T : Set (Ambient g d)} {F : Ambient g d → Amb (d+1)}
      (hF : ContDiffOn ℝ (⊤ : ℕ∞) F T) (hT : MapsTo (shiftedField V) U T) :
      ContDiffOn ℝ (⊤ : ℕ∞) (pull V F) (U ×ˢ (univ : Set (EuclidCoords g.X d))) := by
    have he : pull V F = fun p => F (shiftedField V p.1) := by
      funext p
      unfold pull
      rw [hshift]
    rw [he]
    exact hF.comp ((hcont V).comp contDiff_fst).contDiffOn
      (fun _ hp' => hT hp'.1 : MapsTo (fun p : Phase g d => shiftedField V p.1) _ T)
  obtain ⟨h₀, h₁, hδ⟩ := A.spin_bound (z := z) (hU := hU.prod isOpen_univ) (hp := ⟨hp, trivial⟩)
    (ls := ls) hloc hjet hac hV₀ hV₁
    (hcomp _ (hloc.2.2 x) fun _ hw => hw.1.2) (hcomp _ (hloc.2.2 x) fun _ hw => hw.2.2)
  have h := A.centre_bd h₀ h₁ hδ fun k =>
    A.frame_bound hf hτ _ (by simp) ((hf₀ _).contDiffAt (ho₀.mem_nhds hp₀))
      ((hf₁ _).contDiffAt (ho₁.mem_nhds hp₁))
      (hcomp _ (hf₀ _) fun _ hw => hw.1.1) (hcomp _ (hf₁ _) fun _ hw => hw.2.1)
  simpa only [abs_of_nonneg (sub_nonneg.mpr A.t_le), abs_of_nonneg A.t_nonneg,
    sub_add_cancel, one_mul] using h

end

end SigmaModel.PenaltyPairMoments.Endpoints



