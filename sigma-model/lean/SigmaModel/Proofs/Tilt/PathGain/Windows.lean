module

public import SigmaModel.Proofs.Tilt.PathGain.Ancestors
public import SigmaModel.Proofs.Cal.RestrictedCoupling.Geometry
public import SigmaModel.Proofs.Cal.RestrictedLipschitz.Geometry

/-! # Joint windows containing the ordinary blocks of TiltPathGain (P2:L5721–5726) -/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.Tilt

namespace SigmaModel.TiltPathGain

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs}

noncomputable def anchorWindows (hs : s.Valid) (ik : Fin (s.J+1))
    (N : ℕ) (x : s.LevelSite true (Fin.last s.J)) : Cal.JointWindows s true ik :=
  let := s.levelNeZero hs true (Fin.last s.J)
  (fun l => Cal.descendants s hs true l.val (Fin.last s.J) (neighbourhood {x} (2*N)), ∅)

private theorem project_anchorWindows (ik : Fin (s.J+1)) (N : ℕ)
    (x : s.LevelSite true (Fin.last s.J)) :
    let := s.levelNeZero hs true (Fin.last s.J)
    (anchorWindows hs ik N x).project = neighbourhood {x} (2*N) := by
  classical
  let := s.levelNeZero hs true (Fin.last s.J)
  ext y
  simp only [Cal.JointWindows.project, anchorWindows, Finset.image_empty, Finset.union_empty,
    Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Cal.descendants,
    Finset.mem_filter]
  constructor
  · rintro ⟨l, z, hz, rfl⟩
    exact hz
  · intro hy
    exact ⟨⟨Fin.last s.J, Fin.le_last _⟩, y,
      by rwa [CalRestrictedCoupling.ancestor_self hs], CalRestrictedCoupling.ancestor_self hs _ _⟩

theorem anchorWindows_valid (ik : Fin (s.J+1)) (N m : ℕ)
    (x : Fin m → s.LevelSite true (Fin.last s.J)) (hx : Function.Injective x) :
    Cal.JointWindows.valid (anchorWindows hs ik N ∘ x) (4*N) ((4*N+1)^2) := by
  classical
  let := s.levelNeZero hs true (Fin.last s.J)
  constructor
  · intro a
    change (anchorWindows hs ik N (x a)).project.Nonempty ∧
      Hist.setDiameter (anchorWindows hs ik N (x a)).project ≤ 4*N
    rw [project_anchorWindows]
    have hx₀ : x a ∈ neighbourhood {x a} (2*N) := by
      simp [neighbourhood, siteDist]
    refine ⟨⟨_, hx₀⟩, Finset.sup_le fun y hy => Finset.sup_le fun z hz => ?_⟩
    have hy' : siteDist y (x a) ≤ 2*N := by simpa [neighbourhood] using hy
    have hz' : siteDist (x a) z ≤ 2*N := by
      rw [Bg.PathGeometry.dist_comm]
      simpa [neighbourhood] using hz
    exact (Bg.PathGeometry.dist_triangle y (x a) z).trans (by omega)
  · intro y
    refine (Finset.card_le_card_of_injOn (t := neighbourhood {y} (2*N)) x ?_ hx.injOn).trans ?_
    · intro a ha
      have h := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
      change y ∈ (anchorWindows hs ik N (x a)).project at h
      rw [project_anchorWindows] at h
      simpa [neighbourhood, Bg.PathGeometry.dist_comm y (x a)] using h
    · simpa [show 2 * (2 * N) = 4 * N by omega] using
        CalRestrictedLipschitz.card_neighbourhood_le ({y} : Finset _) (2*N)

theorem block_mem_anchorWindows (ik : Fin (s.J+1)) (N : ℕ)
    (x : s.LevelSite true (Fin.last s.J)) (l : Fin s.J) (hl : ik ≤ l.castSucc)
    (hg : (s.grid hs true l).Legal) {a : Site 0 0} (ha : a ∈ offsetBox N)
    (z : s.LevelSite true l.castSucc)
    (hz : (s.grid hs true l).index z = placed s.L (s.J-l.succ.val) x a) :
    z ∈ (anchorWindows hs ik N x).1 ⟨l.castSucc, hl⟩ := by
  classical
  let := s.levelNeZero hs true (Fin.last s.J)
  change z ∈ Cal.descendants s hs true l.castSucc (Fin.last s.J) (neighbourhood {x} (2*N))
  have hproj : Cal.ancestor s true l.castSucc (Fin.last s.J) z ∈ neighbourhood {x} (2*N) := by
    have hstep := CalRestrictedCoupling.ancestor_step l hg (Fin.last s.J) l.isLt z
    rw [hstep, hz]
    simp only [neighbourhood, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, exists_eq_left]
    exact ancestor_placed_dist s hs l.succ x ha
  let := s.levelNeZero hs true l.castSucc
  unfold Cal.descendants
  exact (@Finset.mem_filter _ _ _ _ _).mpr ⟨Finset.mem_univ _, hproj⟩

theorem measurable_read_anchorWindows (E : Cal.Reference D true) (ik : Fin (s.J+1))
    (N : ℕ) (x : s.LevelSite true (Fin.last s.J)) :
    Measurable ((anchorWindows hs ik N x).read E) := by
  unfold Cal.JointWindows.read Cal.restrictField
  refine (Measurable.of_eval fun l => Measurable.of_eval fun z => ?_).prodMk
    (Measurable.of_eval fun z => (Finset.notMem_empty z.val z.property).elim)
  exact (measurable_pi_apply z.val).comp ((measurable_pi_apply l.val).comp measurable_fst.snd)

end SigmaModel.TiltPathGain
