module

public import Phi44.Proofs.Foundations.GPPS.Cluster.Paths

/-! # Translation of the labelled current graph -/

open Set

namespace Phi44.Proofs.GPPSCluster

open Phi44.GPPS

private theorem shiftPort_cancel (a : Site) (p : ColouredPort Site) :
    shiftPort (-a) (shiftPort a p) = p := by
  rcases p with ⟨c, (⟨(_ | y), i⟩ | i)⟩ <;> simp [shiftPort]

private theorem shiftPort_injective (a : Site) : Function.Injective (shiftPort a) :=
  Function.LeftInverse.injective (shiftPort_cancel a)

/-- Translation of a vertex changes its site and the other endpoint in
its port, keeping the copy and colour indices. -/
@[expose] public def translateVertex (a : Site) : ClusterVertex ≃ ClusterVertex where
  toFun := Option.map fun u => (u.1 + a, shiftPort a u.2)
  invFun := Option.map fun u => (u.1 + -a, shiftPort (-a) u.2)
  left_inv := by
    rintro (_ | ⟨x, p⟩)
    · rfl
    · simp [shiftPort_cancel]
  right_inv := by
    rintro (_ | ⟨x, p⟩)
    · rfl
    · have h := shiftPort_cancel (-a) p
      rw [neg_neg] at h
      simp [h]

private theorem vertex_shift_iff (a : Site) (q : ClusterPair) (u : ClusterVertex) :
    u ∈ (clusterGraph (shiftTangled a q)).vertices ↔
      translateVertex a u ∈ (clusterGraph q).vertices := by
  rcases u with (_ | ⟨x, c, (⟨(_ | y), i⟩ | i)⟩)
  · rfl
  · cases c <;> simp [clusterGraph, tangledGraph, IsGraphVertex, translateVertex, shiftPort]
  · cases c <;> simp [clusterGraph, tangledGraph, IsGraphVertex, translateVertex, shiftPort, shiftTangled]
  · rfl

private theorem portLink_shift_iff (a : Site) (q : ClusterPair) (x y : Site)
    (p r : ColouredPort Site) :
    portLink (shiftTangled a q) x p y r ↔
      portLink q (x + a) (shiftPort a p) (y + a) (shiftPort a r) := by
  have hxy : x = y ↔ x + a = y + a :=
    ⟨congrArg (· + a), add_right_cancel⟩
  unfold portLink
  apply or_congr
  · exact and_congr hxy
      (and_congr (not_congr (shiftPort_injective a).eq_iff.symm) Iff.rfl)
  · refine exists_congr fun c => exists_congr fun i => ?_
    have hb (s : ColouredPort Site) (z : Site) :
        s = (c, .inl (some z, i)) ↔ shiftPort a s = (c, .inl (some (z + a), i)) :=
      (shiftPort_injective a).eq_iff.symm
    refine and_congr (not_congr hxy) (and_congr (hb _ _) (and_congr (hb _ _) ?_))
    cases c <;> rfl

private theorem adj_shift_iff (a : Site) (q : ClusterPair) (u v : ClusterVertex) :
    ClusterAdj (shiftTangled a q) u v ↔ ClusterAdj q (translateVertex a u) (translateVertex a v) := by
  rcases u with (_ | ⟨x, p⟩)
  · exact iff_of_false (fun h => Bool.noConfusion (show false = true from h.1))
      (fun h => Bool.noConfusion (show false = true from h.1))
  rcases v with (_ | ⟨y, r⟩)
  · exact iff_of_false (fun h => Bool.noConfusion (show false = true from h.2.1))
      (fun h => Bool.noConfusion (show false = true from h.2.1))
  change ClusterAdj _ (some (x, p)) (some (y, r)) ↔
    ClusterAdj _ (some (x + a, shiftPort a p)) (some (y + a, shiftPort a r))
  rw [cluster_adj_iff, cluster_adj_iff]
  exact and_congr (vertex_shift_iff a q _) (and_congr (vertex_shift_iff a q _)
    (or_congr (portLink_shift_iff a q _ _ _ _) (portLink_shift_iff a q _ _ _ _)))

public theorem connectedIn_shift_iff (a : Site) (q : ClusterPair) (W : Set ClusterVertex)
    (u v : ClusterVertex) :
    CurrentConnectedIn ((translateVertex a) ⁻¹' W) (shiftTangled a q) u v ↔
      CurrentConnectedIn W q (translateVertex a u) (translateVertex a v) := by
  constructor
  · apply connectedIn_map (translateVertex a) (fun _ h => h)
    · exact fun u _ => (vertex_shift_iff a q u).mp
    · exact fun u v hu hv h => connectedIn_of_adj ((adj_shift_iff a q u v).mp h) hu hv
  · let e := translateVertex a
    change CurrentConnectedIn W q (e u) (e v) → _
    intro h
    have hv (u : ClusterVertex) (_ : u ∈ W) (hu : u ∈ (clusterGraph q).vertices) :
        e.symm u ∈ (clusterGraph (shiftTangled a q)).vertices := by
      apply (vertex_shift_iff a q _).mpr
      change e (e.symm u) ∈ (clusterGraph q).vertices
      rwa [e.apply_symm_apply]
    have ha (u v : ClusterVertex) (hu : u ∈ W) (hv' : v ∈ W) (h : ClusterAdj q u v) :
        CurrentConnectedIn (e ⁻¹' W) (shiftTangled a q) (e.symm u) (e.symm v) := by
      apply connectedIn_of_adj _ (by simpa using hu) (by simpa using hv')
      apply (adj_shift_iff a q _ _).mpr
      change ClusterAdj q (e (e.symm u)) (e (e.symm v))
      rwa [e.apply_symm_apply, e.apply_symm_apply]
    have hh := connectedIn_map e.symm (W := W) (Z := e ⁻¹' W) (fun u hu => by simpa using hu)
      hv ha h
    simpa only [e.symm_apply_apply] using hh

public theorem infiniteIn_shift_iff (a : Site) (q : ClusterPair) (W : Set ClusterVertex)
    (u : ClusterVertex) :
    infiniteIn ((translateVertex a) ⁻¹' W) (shiftTangled a q) u ↔
      infiniteIn W q (translateVertex a u) := by
  let e := translateVertex a
  have he : {v | CurrentConnectedIn (e ⁻¹' W) (shiftTangled a q) u v} =
      e ⁻¹' {v | CurrentConnectedIn W q (e u) v} := by
    ext v
    exact connectedIn_shift_iff a q W u v
  unfold infiniteIn
  rw [he]
  exact ⟨fun h => fun hf => h (hf.preimage e.injective.injOn),
    fun h => h.preimage (fun x _ => e.surjective x)⟩

public theorem latticeDegree_shift (a : Site) (q : ClusterPair) (x : Site) :
    latticeDegree (shiftTangled a q) x = latticeDegree q (x + a) := by
  unfold latticeDegree
  apply Finset.sum_congr rfl
  intro k _
  have h₁ : x + unitVec k + a = x + a + unitVec k := by abel
  have h₂ : x - unitVec k + a = x + a - unitVec k := by abel
  simp only [shiftTangled, Sym2.map_mk, Option.map_some, h₁, h₂]

public theorem siteLift_translate (a : Site) (S : Set Site) :
    (translateVertex a) ⁻¹' siteLift ((· + a) '' S) = siteLift S := by
  ext u
  rcases u with (_ | ⟨x, p⟩)
  · rfl
  · change x + a ∈ (· + a) '' S ↔ x ∈ S
    exact ⟨fun ⟨y, hy, he⟩ => (add_right_cancel he) ▸ hy,
      fun hx => ⟨x, hx, rfl⟩⟩

end Phi44.Proofs.GPPSCluster
