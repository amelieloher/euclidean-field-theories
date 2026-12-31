module

public import SigmaModel.Statements.Stiff.Locality
public import SigmaModel.Proofs.Stiff.WallDerivatives.Centres
public import SigmaModel.Proofs.Stiff.FrameTransport.Transport
public import SigmaModel.Proofs.Euclid.Recursion.JetWords
public import SigmaModel.Proofs.Stiff.HistoryInput.General

/-!
# PenaltyPairMoments: locality and affine coordinate jets
P2:L2688–2693. The distance to a change is Lipschitz, and a common increment preserves
agreement wherever the base fields already agree.
-/

public section

namespace SigmaModel.PenaltyPairMoments

open Compact Stiff ConditionalTaylor Set Filter
open scoped Topology

noncomputable section

variable {g : Grid} {d : ℕ}

theorem changedDist_nonneg {R n : ℕ} (V W : Config (Site R R) n) (y : Site R R) :
    0 ≤ changedDist V W y :=
  Real.iInf_nonneg fun _ => Nat.cast_nonneg _

theorem changedDist_le_of_ne {R n : ℕ} {V W : Config (Site R R) n} {x y : Site R R}
    (h : V y ≠ W y) : changedDist V W x ≤ siteDist x y :=
  ciInf_le ⟨0, by rintro _ ⟨z, rfl⟩; positivity⟩ (⟨y, h⟩ : {y // V y ≠ W y})

theorem changedDist_le_add {R n : ℕ} (V W : Config (Site R R) n) (x y : Site R R) :
    changedDist V W y ≤ (siteDist x y : ℝ) + changedDist V W x := by
  by_cases he : V = W
  · subst W
    have h : ∀ u : Site R R, changedDist V V u = 0 := fun u => by
      let : IsEmpty {z // V z ≠ V z} := ⟨fun z => z.2 rfl⟩
      simp [changedDist]
    simp [h]
  obtain ⟨z, hz⟩ := Function.ne_iff.mp he
  let : Nonempty {z // V z ≠ W z} := ⟨⟨z, hz⟩⟩
  have h : changedDist V W y - (siteDist x y : ℝ) ≤ changedDist V W x := by
    unfold changedDist at ⊢
    change changedDist V W y - (siteDist x y : ℝ) ≤
      ⨅ z : {z // V z ≠ W z}, (siteDist x z.1 : ℝ)
    refine le_ciInf fun z => sub_le_iff_le_add.mpr ?_
    rw [add_comm, Bg.PathGeometry.dist_comm x y]
    exact (changedDist_le_of_ne z.2).trans (by
      exact_mod_cast Bg.PathGeometry.dist_triangle y x z.1)
  exact sub_le_iff_le_add.mp h |>.trans_eq (add_comm _ _)

theorem ball_siteDist_le {R : ℕ} [NeZero R] {x y : Site R R} {j : ℕ} (hy : y ∈ ball x j) :
    siteDist x y ≤ 2*j := by
  unfold ball square at hy
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hk
  have key (c : ZMod R) (n : ℕ) (hn : n < 2*j+1) :
      (c - (c - (j : ZMod R) + (n : ZMod R))).valMinAbs.natAbs ≤ j := by
    have he : c - (c - (j : ZMod R) + (n : ZMod R)) =
        (((j : ℤ) - n : ℤ) : ZMod R) := by push_cast; ring
    rw [he]
    have h := ZMod.natAbs_min_of_le_div_two R _ ((j : ℤ) - n)
      (ZMod.coe_valMinAbs (((j : ℤ) - n : ℤ) : ZMod R)) (ZMod.natAbs_valMinAbs_le _)
    exact h.trans (by omega)
  unfold siteDist
  exact (add_le_add (key x.1 k.1 hk.1) (key x.2 k.2 hk.2)).trans (by omega)

theorem centre_agree {V W : Config g.Y (d+1)} {j : ℕ} {x : g.X}
    (h : (2*j : ℝ) < changedDist V W (g.index x)) :
    ∀ y ∈ ball (g.index x) j, V y = W y := by
  intro y hy
  by_contra hn
  exact (not_le.mpr h) ((changedDist_le_of_ne hn).trans (by
    exact_mod_cast ball_siteDist_le hy))

abbrev Phase (g : Grid) (d : ℕ) := (PairLabel g d → ℝ) × EuclidCoords g.X d

abbrev Label (g : Grid) (d : ℕ) := PairLabel g d ⊕ EuclidCoord g.X d

abbrev Ambient (g : Grid) (d : ℕ) := g.Y → Amb (d+1)

@[expose] def labelBlock (x : g.X) : Label g d → g.Y
  | .inl none => g.index x
  | .inl (some (y, _)) => y
  | .inr (y, _) => g.index y

@[expose] def markScale (s : ℝ) : Label g d → ℝ
  | .inl none => s
  | _ => 1

@[expose] def directions (s : ℝ) (l : Label g d) : Phase g d :=
  markScale s l • EuclidRecursion.jetDirection l

@[expose] def increment : Phase g d →L[ℝ] Ambient g d :=
  ContinuousLinearMap.pi fun y =>
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (d+1) => ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i =>
        (ContinuousLinearMap.proj (some (y, i) : PairLabel g d)).comp
          (ContinuousLinearMap.fst ℝ _ _))

theorem increment_apply (p : Phase g d) :
    increment p = coordField (fun c => p.1 (some c)) := rfl

theorem increment_base (t : ℝ) (z : EuclidCoords g.X d) :
    increment (pairPoint g d t, z) = 0 := by
  ext y i
  rfl

theorem increment_directions (s : ℝ) (l : Label g d) :
    increment (directions s l) = match l with
    | .inl (some (y, k)) => Pi.single y (EuclideanSpace.single k 1)
    | _ => 0 := by
  classical
  rcases l with (_ | ⟨y, k⟩) | c
  · ext y k
    simp [directions, markScale, EuclidRecursion.jetDirection, increment_apply, coordField]
  · ext b i
    by_cases hb : b = y
    · subst b
      simp [directions, markScale, EuclidRecursion.jetDirection, increment_apply, coordField,
        EuclideanSpace.single, Pi.single, Function.update_apply, eq_comm]
    · simp [directions, markScale, EuclidRecursion.jetDirection, increment_apply, coordField,
        Pi.single_eq_of_ne, hb, Prod.ext_iff]
  · ext y k
    simp [directions, markScale, EuclidRecursion.jetDirection, increment_apply, coordField]

@[expose] def coarseBase (V : Config g.Y (d+1)) : Ambient g d := fun y => (V y : Amb (d+1))

@[expose] def pull (V : Config g.Y (d+1)) {F : Type*} (f : Ambient g d → F) (p : Phase g d) : F :=
  f (coarseBase V + increment p)

theorem pull_base {F : Type*} (V : Config g.Y (d+1)) (f : Ambient g d → F)
    (t : ℝ) (z : EuclidCoords g.X d) :
    pull V f (pairPoint g d t, z) = f (coarseBase V) := by
  simp [pull, increment_base]

theorem pull_jet {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (V : Config g.Y (d+1)) {f : Ambient g d → F} (t : ℝ) (z : EuclidCoords g.X d)
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f (coarseBase V)) {m : ℕ} (v : Fin m → Phase g d) :
    iteratedFDeriv ℝ m (pull V f) (pairPoint g d t, z) v =
      iteratedFDeriv ℝ m f (coarseBase V) (fun i => increment (v i)) := by
  have hs : ContDiffAt ℝ (m : ℕ) (fun w => f (coarseBase V + w))
      (increment (pairPoint g d t, z)) := by
    rw [increment_base]
    refine ContDiffAt.comp (g := f) (f := fun w => coarseBase V + w) 0 ?_
      (contDiffAt_const.add contDiffAt_id)
    simpa only [add_zero] using hf.of_le (show (m : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)
  have hlocal := hs.eventually (by simp)
  obtain ⟨U, hUsub, hU, hp⟩ := eventually_nhds_iff.mp hlocal
  have hd : ContDiffOn ℝ (m : ℕ) (fun w => f (coarseBase V + w)) U :=
    fun w hw => (hUsub w hw).contDiffWithinAt
  change iteratedFDeriv ℝ m ((fun w => f (coarseBase V + w)) ∘ increment)
    (pairPoint g d t, z) v = _
  rw [CompactHistoryInput.iteratedFDeriv_comp_clm hU hd increment hp le_rfl v,
    increment_base, iteratedFDeriv_comp_add_left, add_zero]

end

end SigmaModel.PenaltyPairMoments



