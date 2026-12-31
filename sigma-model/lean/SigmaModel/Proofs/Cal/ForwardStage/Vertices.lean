module

public import SigmaModel.Proofs.Cal.ForwardStage.LocalKernel
public import SigmaModel.Proofs.Cal.ForwardStage.Seeds
public import SigmaModel.Proofs.Compact.Laws.WeightSupport

/-!
# Local conditional vertex draws, P2:L4604, L4646
Each vertex reads the spins on its incident faces. Its seed is at its own spin site.
-/

public section

open MeasureTheory ProbabilityTheory
open SigmaModel.Compact SigmaModel.Cal

namespace SigmaModel.CalForwardStage

private theorem terminalStart_lt {R K y : ℕ} (hy : y < R / K) (hK : 0 < K) :
    terminalStart K R y < R := by
  have hmul := Nat.mul_lt_mul_of_pos_left hy hK
  have hmod := Nat.mod_add_div R K
  unfold terminalStart
  split_ifs <;> omega

private theorem terminalStart_injective {R K : ℕ} (hK : 0 < K) :
    Function.Injective (terminalStart K R) := by
  have mono : StrictMono (terminalStart K R) := by
    intro x y hxy
    have hmul := Nat.mul_lt_mul_of_pos_left hxy hK
    have hy : y ≠ 0 := by omega
    simp only [terminalStart, ite_eq_right hy]
    split_ifs with hx
    · subst x
      have hmod := Nat.mod_lt R hK
      have hyK : K ≤ K*y := by simpa using Nat.mul_le_mul_left K (show 1 ≤ y by omega)
      omega
    · simpa using hmul
  exact mono.injective

private theorem spinSite_injective {R K : ℕ} [NeZero (R/K)] (hK : 0 < K) :
    Function.Injective (spinSite R K) := by
  have ha (y : ZMod (R/K)) :
      ((terminalStart K R y.val : ℕ) : ZMod R).val = terminalStart K R y.val :=
    ZMod.val_natCast_of_lt (terminalStart_lt y.val_lt hK)
  intro x y h
  apply Prod.ext
  · apply ZMod.val_injective _
    apply terminalStart_injective hK
    have he := congrArg (fun a : Site R R => a.1.val) h
    change ((terminalStart K R x.1.val : ℕ) : ZMod R).val =
      ((terminalStart K R y.1.val : ℕ) : ZMod R).val at he
    simpa only [ha] using he
  · apply ZMod.val_injective _
    apply terminalStart_injective hK
    have he := congrArg (fun a : Site R R => a.2.val) h
    change ((terminalStart K R x.2.val : ℕ) : ZMod R).val =
      ((terminalStart K R y.2.val : ℕ) : ZMod R).val at he
    simpa only [ha] using he

private theorem spinSite_mem_incident {R K : ℕ} (y : Site (R/K) (R/K)) :
    spinSite R K y ∈ incident (R := R) (K := K) y := by
  have h : spinSite R K y ∈ faceSites y := by
    refine Finset.mem_image.mpr ⟨(0,0),Finset.mem_univ _,?_⟩
    simp
  unfold incident
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))

private theorem isClosed_admissible {R K n : ℕ} (a₂ : ℝ) :
    IsClosed {q : Config (Site R R) n | outputAdmissible (K := K) a₂ q} := by
  have he : {q : Config (Site R R) n | outputAdmissible (K := K) a₂ q} =
      ⋂ e : Bond R, {q | chord q e ≤
        2 * (if (if e.2 = 0 then e.1.2.val else e.1.1.val) ∈ terminalAxis K R
          then 8 else a₂) / K} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, outputAdmissible]
  rw [he]
  exact isClosed_iInter fun e => isClosed_le (CompactLaws.continuous_chord e) continuous_const

private theorem map_uniform_anchors {R K : ℕ} [NeZero R] [NeZero (R/K)] (hK : 0 < K) :
    (siteUniformLaw R).map (fun u y => u (spinSite R K y)) = siteUniformLaw (R/K) := by
  classical
  let A := Finset.univ.image (spinSite R K)
  let e : Site (R/K) (R/K) ≃ A := Equiv.ofBijective
    (fun y => ⟨spinSite R K y,Finset.mem_image.mpr ⟨y,Finset.mem_univ _,rfl⟩⟩)
    ⟨fun x y h => spinSite_injective hK (congrArg Subtype.val h), by
      rintro ⟨y,hy⟩
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy
      exact ⟨x,rfl⟩⟩
  let f : (A → unitInterval) → SiteUniforms (R/K) := fun u y => u (e y)
  have hm : Measurable f := Measurable.of_eval fun y => measurable_pi_apply (e y)
  have hr : (siteUniformLaw R).map (A.restrict : SiteUniforms R → A → unitInterval) =
      Measure.pi fun _ : A => (volume : Measure unitInterval) := by
    rw [siteUniformLaw, ← Measure.infinitePi_eq_pi]
    exact Measure.infinitePi_map_restrict _ (I := A)
  change (siteUniformLaw R).map (f ∘ A.restrict) = _
  rw [← Measure.map_map hm (Measurable.of_eval fun y => measurable_pi_apply y.val), hr]
  have hf : f = MeasurableEquiv.piCongrLeft (fun _ => unitInterval) e.symm := by
    funext u y
    simp [f, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  rw [hf]
  exact (measurePreserving_piCongrLeft (fun _ => (volume : Measure unitInterval)) e.symm).map_eq

theorem vertex_sampler {R K n : ℕ} [NeZero R] [NeZero (R/K)] (hK : 0 < K) (hn : 0 < n)
    (a₂ : ℝ) (Q : Kernel (Config (Site R R) n) (Vertices R K n))
    (Qy : Site (R/K) (R/K) → Kernel (Config (Site R R) n) (Vertex n))
    [∀ y, IsMarkovKernel (Qy y)]
    (hQ : ∀ q, Q q = Measure.pi fun y => Qy y q)
    (hlocal : ∀ y q q', outputAdmissible (K := K) a₂ q → outputAdmissible (K := K) a₂ q' →
      Set.EqOn q q' (incident (R := R) (K := K) y) → Qy y q = Qy y q') :
    ∃ F : Config (Site R R) n × SiteUniforms R → Vertices R K n, Measurable F ∧
      (∀ y q q' u u', Set.EqOn q q' (incident (R := R) (K := K) y) →
        (∀ x ∈ incident (R := R) (K := K) y, u x = u' x) → F (q,u) y = F (q',u') y) ∧
      ∀ q, outputAdmissible (K := K) a₂ q →
        (siteUniformLaw R).map (fun u => F (q,u)) = Q q := by
  let e : Sph n := ⟨EuclideanSpace.single ⟨0,hn⟩ 1, by simp⟩
  have : Nonempty (Vertex n) := ⟨(e, fun _ => ⟨0, by norm_num⟩)⟩
  let B := fun y : Site (R/K) (R/K) => incident (R := R) (K := K) y
  let p := fun y (q : Config (Site R R) n) (x : B y) => q x.val
  have hp y : Continuous (p y) := continuous_pi fun x => continuous_apply x.val
  have hs y := sample_local_kernel (p y) (hp y) (isClosed_admissible (R := R) (K := K) a₂)
    (fun _ => e) (Qy y) (fun q hq q' hq' he =>
      hlocal y q q' hq hq' (fun x hx => congrFun he ⟨x,hx⟩))
  choose sample hm hsample using hs
  let F : Config (Site R R) n × SiteUniforms R → Vertices R K n :=
    fun z y => sample y (p y z.1,z.2 (spinSite R K y))
  have hF : Measurable F := Measurable.of_eval fun y =>
    (hm y).comp (((hp y).measurable.comp measurable_fst).prodMk
      ((measurable_pi_apply _).comp measurable_snd))
  refine ⟨F, hF, ?_, ?_⟩
  · intro y q q' u u' hq hu
    have he : p y q = p y q' := funext fun x => hq x.prop
    change sample y (p y q,u (spinSite R K y)) = sample y (p y q',u' (spinSite R K y))
    rw [he, hu _ (spinSite_mem_incident y)]
  · intro q hq
    let N : SiteUniforms (R/K) → Vertices R K n := fun u y => sample y (p y q,u y)
    have hN : Measurable N := Measurable.of_eval fun y =>
      (hm y).comp (measurable_const.prodMk (measurable_pi_apply y))
    let anchor : SiteUniforms R → SiteUniforms (R/K) := fun u y => u (spinSite R K y)
    have ha : Measurable anchor := Measurable.of_eval fun y => measurable_pi_apply _
    change (siteUniformLaw R).map (N ∘ anchor) = _
    rw [← Measure.map_map hN ha, show _ = _ from map_uniform_anchors (R := R) (K := K) hK, hQ]
    have hsam y : (volume : Measure unitInterval).map (fun u => sample y (p y q,u)) = Qy y q :=
      hsample y q hq
    have hsig (y : Site (R/K) (R/K)) : SigmaFinite ((volume : Measure unitInterval).map
        (fun u => sample y (p y q,u))) := by rw [hsam]; infer_instance
    change (Measure.pi fun _ : Site (R/K) (R/K) => (volume : Measure unitInterval)).map
      (fun u y => sample y (p y q,u y)) = _
    have hmy (y : Site (R/K) (R/K)) : Measurable (fun u => sample y (p y q,u)) :=
      (hm y).comp measurable_prodMk_left
    rw [Measure.pi_map_pi (fun y => (hmy y).aemeasurable)]
    exact congrArg Measure.pi (funext hsam)

end SigmaModel.CalForwardStage
