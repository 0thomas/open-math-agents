import OMAReductions.R_mo_440101_R1

/-!
# Proper subgroups have finite exponent

Credit: @MonMothma1ABY. Source: IGT's question
https://mathoverflow.net/questions/440101, stated by @petepp2 and
reduced by @bigdegenenergy in #365181.

Mark a point outside H. Among the pullbacks of H choose a minimal one
for the well-founded relation associated to that point. Every sufficiently
late pullback has exponent dividing the chosen exponent, so the same
positive integer kills all elements of H.
-/

theorem OMA.solution : OMA.R_mo_440101_R1.H2 := by
  intro F _ e G _ f fin compat cover wf H proper
  obtain ⟨g,hg⟩ : ∃ g : G, g ∉ H := by
    by_contra! all
    exact proper (top_unique fun x _ => all x)
  obtain ⟨i,a,rfl⟩ := cover g
  let U (n : ℕ) := H.comap (f n)
  let stage (n : ℕ) : Σ n, Subgroup (F n) := ⟨n,U n⟩
  obtain ⟨_,⟨m,rfl⟩,minimal⟩ := (wf i a).has_min (Set.range stage) (Set.range_nonempty _)
  have bound (n : ℕ) (hi : i ≤ n) (hm : m < n) :
      Monoid.exponent (U n) ∣ Monoid.exponent (U m) := by
    by_contra bad
    refine minimal (stage n) ⟨n,rfl⟩ ⟨hi,hm,?_,?_,bad⟩
    · rintro _ ⟨x,hx,rfl⟩
      change f n (e m n hm.le x) ∈ H
      rwa [compat]
    · change f n (e i n hi a) ∉ H
      rwa [compat]
  have kills : Monoid.exponent H ∣ Monoid.exponent (U m) := by
    apply Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr
    intro x
    obtain ⟨j,y,hy⟩ := cover (x : G)
    let n := i+j+m+1
    have hj : j ≤ n := by unfold n;omega
    have eq : f n (e j n hj y) = (x : G) := (compat _ _ _ _).trans hy
    have hmem : e j n hj y ∈ U n := by
      change f n (e j n hj y) ∈ H
      rw [eq]
      exact x.property
    have hn := bound n (by unfold n;omega) (by unfold n;omega)
    have hp := Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hn ⟨_,hmem⟩
    have hpow : (e j n hj y)^Monoid.exponent (U m) = 1 :=
      congrArg (fun z : U n => (z : F n)) hp
    apply Subtype.ext
    change (x : G)^Monoid.exponent (U m) = 1
    rw [←eq,←map_pow,hpow,map_one]
  exact ne_zero_of_dvd_ne_zero Monoid.exponent_ne_zero_of_finite kills
