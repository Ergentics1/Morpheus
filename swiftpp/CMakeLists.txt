cmake_minimum_required(VERSION 3.20)
project(ErgenticsCXX LANGUAGES CXX)

set(CMAKE_CXX_STANDARD 20)
set(CMAKE_CXX_STANDARD_REQUIRED ON)
set(CMAKE_CXX_EXTENSIONS OFF)

add_library(ErgenticsCXX STATIC
    Sources/ErgenticsCXX/src/ergentics_cxx.cpp
    Sources/ErgenticsCXX/src/section7.cpp
    Sources/ErgenticsCXX/src/novelty.cpp
    Sources/ErgenticsCXX/src/section7_cycle5.cpp
)
target_include_directories(ErgenticsCXX PUBLIC
    Sources/ErgenticsCXX/include
)
target_compile_options(ErgenticsCXX PRIVATE
    -O2 -Wall -Wextra -Werror -Werror=deprecated -Werror=deprecated-declarations
    -Wshadow -Wcast-qual -Wformat=2 -Wformat-security
    -Wnull-dereference -Wundef -fno-strict-aliasing
    -fstack-protector-strong -fstack-clash-protection -fcf-protection=full
    -U_FORTIFY_SOURCE -D_FORTIFY_SOURCE=3 -fPIE
)

enable_testing()
add_executable(test_cxx_standalone
    Tests/CXXStandaloneTests/test_cxx_standalone.cpp
)
target_link_libraries(test_cxx_standalone PRIVATE ErgenticsCXX)
target_compile_options(test_cxx_standalone PRIVATE
    -O2 -Wall -Wextra -Werror -Werror=deprecated -Werror=deprecated-declarations
    -Wshadow -Wcast-qual -Wformat=2 -Wformat-security
    -Wnull-dereference -Wundef -fno-strict-aliasing
    -fstack-protector-strong -fstack-clash-protection -fcf-protection=full
    -U_FORTIFY_SOURCE -D_FORTIFY_SOURCE=3 -fPIE
)
target_link_options(test_cxx_standalone PRIVATE
    -pie -Wl,-z,relro,-z,now -Wl,-z,noexecstack
)
add_test(NAME cxx_standalone_swe_sweep COMMAND test_cxx_standalone)
