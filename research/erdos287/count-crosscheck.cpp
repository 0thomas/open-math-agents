// Independent integer check of the Erdős 287 dyadic cardinality bounds.
// Compile with a C++17 compiler supporting unsigned __int128.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>

using Integer = std::uint64_t;
using Wide = unsigned __int128;
constexpr Integer limit = Integer{1} << 36;
constexpr Integer segmentSize = Integer{1} << 20;

struct Block { Integer scale, first, last; };

std::vector<Integer> primeDivisors() {
    Integer maxPrime = 0;
    while ((maxPrime + 1)*(maxPrime + 1) <= 2*limit - 1) ++maxPrime;
    std::vector<bool> composite(maxPrime + 1);
    std::vector<Integer> primes;
    for (Integer p = 2; p <= maxPrime; ++p) {
        if (composite[p]) continue;
        if (p > 3) primes.push_back(p);
        for (Integer j = p*p; j <= maxPrime; j += p) composite[j] = true;
    }
    return primes;
}

// A multiple p*m is 1 modulo 6 (or 12) precisely when m and p have the
// same residue modulo that coefficient, since p is coprime to 6.
void removeMultiples(std::vector<unsigned char>& flags, Integer start, Integer stop,
                     Integer p, Integer coefficient) {
    Integer lowerValue = coefficient*start + 1;
    Integer m = std::max(p, (lowerValue + p - 1)/p);
    m += (p%coefficient + coefficient - m%coefficient)%coefficient;
    Integer firstIndex = (p*m - 1)/coefficient;
    for (Integer index = firstIndex; index < stop; index += p) flags[index-start] = 0;
}

int main() {
    std::vector<Block> blocks;
    std::map<Integer, Integer> counts{{39,0}, {78,0}, {99,0}, {198,0}, {limit/2,0}, {limit,0}};
    for (Integer scale : {3,6}) {
        for (Integer a = scale == 3 ? 199 : 79; a <= limit; ) {
            Integer b = a < 512 ? a : std::min(limit, a + a/128);
            blocks.push_back({scale,a,b});
            counts[a] = counts[b/2] = 0;
            a = b + 1;
        }
    }
    auto primes = primeDivisors();
    Integer total = 0, end = (limit-1)/6 + 1;
    auto query = counts.begin();
    for (Integer start = 0; start < end; start += segmentSize) {
        Integer stop = std::min(end, start + segmentSize);
        std::vector<unsigned char> flags(stop-start, 1);
        if (start == 0) flags[0] = 0;
        for (Integer p : primes) {
            if (p*p > 12*(stop-1)+1) break;
            removeMultiples(flags,start,stop,p,6);
            removeMultiples(flags,start,stop,p,12);
        }
        auto cursor = flags.begin();
        while (query != counts.end()) {
            Integer past = (query->first-1)/6+1;
            if (past > stop) break;
            auto next = flags.begin() + (past-start);
            total += std::count(cursor,next,1);
            query->second = total;
            cursor = next;
            ++query;
        }
        total += std::count(cursor,flags.end(),1);
    }
    if (query != counts.end() || counts[198]-counts[99] != 2 || counts[78]-counts[39] != 0)
        throw std::runtime_error("small endpoint or census check failed");
    for (Block block : blocks) {
        Integer a = block.first, b = block.last;
        Integer exponent = 0, power = 1;
        while (2*power <= a) { power *= 2; ++exponent; }
        Wide numerator = 2*exponent*a + 3*(a-power);
        Wide denominator = 3*a;
        Integer common = counts.at(a)-counts.at(b/2);
        if (block.scale*Wide(common)*numerator*numerator < b*denominator*denominator)
            throw std::runtime_error("logarithmic block inequality failed");
    }
    std::cout << "Verified " << blocks.size() << " blocks through " << limit
              << ". Pairs at the upper endpoint: " << counts[limit]-counts[limit/2] << '\n';
}
