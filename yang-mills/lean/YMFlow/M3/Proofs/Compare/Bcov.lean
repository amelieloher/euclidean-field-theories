module

public import YMFlow.M3.Proofs.Compare.Cov

/-!
# l.compare: `𝔟(ℳ)` is covariant

`𝔟(ℳ)_i = Σ_{jφ} 𝒟_j(i,φ)ℳ(φ,j)` is the trace of the vertex `𝒟'` (`vok_jointDVert`, slots permuted) against the kernel
`ℳ` (`YMFlow.Lib.Ward.VOk.trace`), as the ghost term of the tadpole (`YMFlow.Lib.Ward.tadpole_joint_eq`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ} {b : ℕ}

/-- The derivative of `𝒟` with the slots (gauge parameter, field `j`, field `i`). -/
@[expose] def dB (b : ℕ) (X : Lie N) (c : Fin 3 → JSlot N) : T3 :=
  T3.mk (jointDVert b X (l := 1) fun r => c ((finRotate 3).symm r))

theorem vok_dB (hb : 0 < b) (X : Lie N) : VOk X (jointSiteSites b) fun (_ : Unit) => dB (N := N) b X :=
  (vok_jointDVert hb X 1).perm (finRotate 3).symm

theorem dB_cons (X : Lie N) (φ : GLab N) (j i : JLab N) :
    dB b X (Fin.cons (.inr φ.1, φ.2) (Fin.cons (.inl j.1, j.2) fun _ => (.inl i.1, i.2))) =
      T3.mk fun n => jointDker b X ![j] n i.1 φ.1 i.2 φ.2 := by
  unfold dB
  have e : (fun r => (Fin.cons (.inr φ.1, φ.2) (Fin.cons (.inl j.1, j.2) fun _ => (.inl i.1, i.2)) : Fin 3 → JSlot N)
      ((finRotate 3).symm r)) = Fin.cons (.inl i.1, i.2) (Fin.cons (.inr φ.1, φ.2) fun r =>
        (.inl ((![j] : Fin 1 → JLab N) r).1, ((![j] : Fin 1 → JLab N) r).2)) := by
    funext r; fin_cases r <;> rfl
  rw [e]
  refine T3.ext fun n => ?_
  rw [T3.mk_apply, T3.mk_apply, jointDVert_cons X i.1 φ.1 i.2 φ.2 ![j] n]

variable {ε : ℝ} (K : Construction N ε) (X : Lie N) {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ} (W0 : LocalAction N c₀ Cj₀)
  (W1 : LocalAction N c₁ Cj₁) (H : HaarChart N)

theorem wardBg_trc {M : TKer N (Pt ℤ) JLink} (hM : M.CommMagnetic X (finePtSites K.b) (jointLinkSites K.b))
    (hMc : M.CommColourX X) (hMp : M.PolyGrowth (finePtSites K.b) (jointLinkSites K.b)) (i : JLab N) :
    T3.mk (fun n => wardBg (jointSpace K W0 X W1 H).toLoopGauge M.lab i n) =
      trc (kSlots (T := JSite) Sum.inr Sum.inl (tl M.lab)) (dB K.b X) (fun _ => (.inl i.1, i.2)) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  obtain ⟨s, t⟩ := trc_kSlots (m := 1) Sum.inr_injective Sum.inl_injective (tl M.lab) (dB K.b X) (fun _ => (.inl i.1, i.2))
    ((vok_dB hb X).trc_sm (kOk_kernel (sok_jointSite hb) Sum.inr_injective Sum.inl_injective (fun _ => rfl) (fun _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) hM hMc hMp) (sok_jointSite hb) (finCell_jointSite hb) one_pos () _)
  simp only [dB_cons] at s t
  refine T3.ext fun n => ?_
  rw [t, T3.mk_apply]
  have a := tsum_of_sm (n := n) (s.comp_inj (Equiv.prodComm (JLab N) (GLab N)).injective)
    (g := fun p : JLab N × GLab N => coefProd ![(jointSpace K W0 X W1 H).dV 1 ![p.1] i p.2, fun m => M.lab m p.2 p.1] n)
    fun p => by
      rw [T3.coefProd_two, mul_comm]
      rfl
  exact a.trans (congrArg (fun a : T3 => a n) ((Equiv.prodComm (JLab N) (GLab N)).tsum_eq
    (fun p : GLab N × JLab N => tl M.lab p.1 p.2 * T3.mk fun n => jointDker K.b X ![p.2] n i.1 p.1.1 i.2 p.1.2)))

/-- **`𝔟(ℳ)` is a vertex with one slot** (covariant, decaying from its slot). -/
theorem vok_wardBg {M : TKer N (Pt ℤ) JLink} (hM : M.CommMagnetic X (finePtSites K.b) (jointLinkSites K.b))
    (hMc : M.CommColourX X) (hMp : M.PolyGrowth (finePtSites K.b) (jointLinkSites K.b)) :
    VOk X (jointSiteSites K.b) fun (_ : Unit) => trc (kSlots (T := JSite) Sum.inr Sum.inl (tl M.lab)) (dB K.b X) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  exact (vok_dB hb X).trace (kOk_kernel (sok_jointSite hb) Sum.inr_injective Sum.inl_injective (fun _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) hM hMc hMp) (sok_jointSite hb) (finCell_jointSite hb) one_pos

end YMFlow.M3.Proofs.Compare
