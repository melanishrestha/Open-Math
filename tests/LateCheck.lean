import Late
import Thousand
import JointLate
import Certificate
import Joint

open Erdos11
namespace LateCheck

def minOne (n j : ℕ) := IsLeast {e : ℕ | ∃ k : ℕ, Squarefree k ∧ n = k + 2^e} j

theorem closed {n j : ℕ} (hs : ∃ k : ℕ, Squarefree k ∧ n = k + 2^j)
    (h : ∀ u : ℕ, u < j → ¬ ∃ k : ℕ, Squarefree k ∧ n = k + 2^u) : minOne n j :=
  ⟨hs, fun u hu => le_of_not_gt fun bad => h u bad hu⟩

theorem endpoints :
    minOne 1125957815426641 10 ∧
    minOne 1142409838064777 12 ∧
    minOne 11387974042225030813901381 16 ∧
    minOne o256Input 256 ∧ jointMinima d32Input 33 32 := by
  obtain ⟨_,_,ha,hb⟩ := least_exponent_ten
  obtain ⟨_,_,_,hc,hd⟩ := least_exponent_twelve
  obtain ⟨_,_,he,hf⟩ := least_exponent_sixteen
  obtain ⟨_,_,_,⟨k,_,hk,hk'⟩,hg⟩ := o256First
  obtain ⟨_,_,_,⟨w,_,hw,hw'⟩,hh⟩ := d32First
  obtain ⟨⟨z,_,hz,hz'⟩,hi⟩ := d32Pair
  refine ⟨closed ha hb, closed hc hd, closed he hf, closed ⟨k,hk,hk'⟩ hg,
    closed ⟨w,hw,hw'⟩ hh, ⟨32,32,rfl,z,hz,hz'⟩, ?_⟩
  rintro m ⟨a,b,rfl,h⟩
  by_contra! bad
  exact hi a b (by omega) (by omega) h

theorem witness_compatibility : One o256Input ∧ One d32Input ∧ Two d32Input := by
  obtain ⟨_,_,_,⟨k,_,hk,hk'⟩,_⟩ := o256First
  obtain ⟨_,_,_,⟨w,_,hw,hw'⟩,_⟩ := d32First
  obtain ⟨⟨z,_,hz,hz'⟩,_⟩ := d32Pair
  exact ⟨⟨k,256,hk,hk'⟩, ⟨w,33,hw,hw'⟩, ⟨z,32,32,hz,by rwa [add_assoc]⟩⟩

theorem four_digit_minimum : minOne o1024Input 1024 ∧ One o1024Input := by
  obtain ⟨_,_,_,⟨k,_,hk,he⟩,hf⟩ := o1024First
  exact ⟨closed ⟨k,hk,he⟩ hf, ⟨k,1024,hk,he⟩⟩

end LateCheck
#print axioms LateCheck.four_digit_minimum
#print axioms LateCheck.endpoints
#print axioms LateCheck.witness_compatibility
