module

public import SigmaModel.Proofs.Prob.Path.Correction
public import SigmaModel.Proofs.Prob.Path.Selection

/-! # ProbRectSpinPath

P2:L4596–4602, L6209–6211. A countable dense reference family in the admissible
endpoint space and an affine correction make the uniform cone filling measurable.
-/

public section

open scoped NNReal

namespace SigmaModel

open ProbPath

theorem ProbRectSpinPath.proof : ProbRectSpinPath.Stmt := by
  classical
  intro n hn D hD
  obtain ⟨L,K₀,_,hK₀,hpaths⟩ := reference_paths n hn D hD
  refine ⟨4*(L+2), K₀, by positivity, by omega, ?_⟩
  intro K a b hK ha ha4 hb hb4
  have hK4 : 4 ≤ K := hK₀.trans hK
  have hscale : Scale K a b := ⟨by omega,ha,ha4,hb,hb4⟩
  let p : Sph n := ⟨PiLp.single 2 ⟨0,by omega⟩ (1 : ℝ), by
    rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_single, norm_one]⟩
  let X := Config (ProbRect a b) n × Config (ProbRect a b) n
  let A := {z : X // Admissible D K z}
  let q₀ : Config (ProbRect a b) n := fun _ => p
  have hq₀ : Admissible D K (q₀,q₀) := by
    refine ⟨fun x y _ => ?_, fun _ _ => rfl⟩
    change dist p p ≤ D/K ∧ dist p p ≤ D/K
    rw [dist_self]
    exact ⟨by positivity, by positivity⟩
  let : Nonempty A := ⟨⟨(q₀,q₀),hq₀⟩⟩
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq A
  let r (j : ℕ) : X := (u j).val
  let P (j : ℕ) : ReferencePath (K := K) L (r j).1 (r j).2 :=
    Classical.choice (hpaths hK hscale (u j).property)
  obtain ⟨i, hi, hnear⟩ := measurable_near_index r (1/(K : ℝ))
  let F (z : X × ℝ) : Config (ProbRect a b) n := (P (i z.1)).corrected p z
  have hF : Measurable F := by
    have hM : Measurable (fun z : ℕ × (X × ℝ) => (P z.1).corrected p z.2) :=
      measurable_from_prod_countable_right fun j => (P j).corrected_measurable p
    exact hM.comp ((hi.comp measurable_fst).prodMk measurable_id)
  refine ⟨F,hF,?_⟩
  intro q q' hch hbdy
  have hq : Admissible D K (q,q') := ⟨hch,hbdy⟩
  let z : A := ⟨(q,q'),hq⟩
  obtain ⟨j,hj⟩ := hu.exists_dist_lt z (show 0 < 1/(K : ℝ) by positivity)
  have hj' : dist (q,q') (r j) < 1/(K : ℝ) := hj
  have hc := hnear (q,q') ⟨j,hj'⟩
  have hr : Admissible D K ((r (i (q,q'))).1,(r (i (q,q'))).2) :=
    (u (i (q,q'))).property
  have hc' : dist (q,q') ((r (i (q,q'))).1,(r (i (q,q'))).2) < 1/(K : ℝ) := hc
  exact (P (i (q,q'))).corrected_bounds p hq hr hK4 hc'

end SigmaModel
